(* elab.sml - see elab.sig.

   Hindley-Milner Algorithm W extended to a Core-subset of SML over the
   positioned sml-mlast AST. Unification is destructive over a substitution of
   integer type-variable ids (mirroring sml-hm); generalisation happens at
   `let` and top-level bindings. Diagnostics are accumulated (with spans)
   rather than raised, and unification recovers so all errors surface. *)

structure Elab :> ELAB =
struct
  open Ast

  type pos  = Pos.pos
  type span = Pos.span

  datatype ty =
      TVar    of int
    | TCon    of string * ty list
    | TArrow  of ty * ty
    | TTuple  of ty list
    | TRecord of (string * ty) list * ty option

  type result = { types : (span * ty) list, diagnostics : (span * string) list }

  (* ---- small set helpers over int (type-variable ids) ---- *)
  fun memInt x xs = List.exists (fn y => y = x) xs
  fun insInt (x, xs) = if memInt x xs then xs else x :: xs
  fun unionInt (xs, ys) = List.foldr insInt ys xs
  fun diffInt (xs, ys) = List.filter (fn x => not (memInt x ys)) xs

  (* ---- record-label ordering: integer labels numerically (and before
         alphabetic labels), everything else lexicographically ---- *)
  fun isNumLabel s = s <> "" andalso CharVector.all Char.isDigit s
  (* Compare two all-digit labels by numeric value. Uses arbitrary-precision
     IntInf so oversized labels can never overflow the (possibly 32-bit) default
     `int` -- this is total and deterministic across MLton and Poly/ML. The
     valOf-free `case` falls back to lexicographic order should a label somehow
     not parse, so no unchecked `valOf` ever sits on the path. *)
  fun numLabelCompare (a, b) =
    case (IntInf.fromString a, IntInf.fromString b) of
        (SOME x, SOME y) => IntInf.compare (x, y)
      | _ => String.compare (a, b)
  fun labelLt (a, b) =
    case (isNumLabel a, isNumLabel b) of
        (true, true) => numLabelCompare (a, b) = LESS
      | (true, false) => true
      | (false, true) => false
      | (false, false) => String.compare (a, b) = LESS
  (* stable insertion sort of record fields by label *)
  fun insSortFields fs =
    let
      fun ins (x, []) = [x]
        | ins (x as (lx, _), (y as (ly, _)) :: ys) =
            if labelLt (lx, ly) then x :: y :: ys else y :: ins (x, ys)
    in List.foldr ins [] fs end

  (* ===================== canonical pretty-printer ===================== *)
  fun tyToString t0 =
    let
      (* structurally flatten record tails that point at concrete records *)
      fun flat (fs, NONE) = (fs, NONE)
        | flat (fs, SOME t) =
            (case t of
                 TRecord (fs2, tl2) => flat (fs @ fs2, tl2)
               | other => (fs, SOME other))
      val seen = ref ([] : int list)
      fun collect u =
        case u of
            TVar n => (if memInt n (!seen) then () else seen := !seen @ [n])
          | TCon (_, xs) => List.app collect xs
          | TArrow (a, b) => (collect a; collect b)
          | TTuple xs => List.app collect xs
          | TRecord (fs, _) => List.app (fn (_, t) => collect t) fs
      val () = collect t0
      val order = !seen
      fun nameOf n =
        let
          fun idx _ [] = 0
            | idx i (x :: xs) = if x = n then i else idx (i + 1) xs
          val i = idx 0 order
        in
          if i < 26 then "'" ^ str (Char.chr (Char.ord #"a" + i))
          else "'t" ^ Int.toString i
        end
      fun arrow (TArrow (a, b)) = star a ^ " -> " ^ arrow b
        | arrow u = star u
      and star (TTuple ts) = String.concatWith " * " (List.map app ts)
        | star u = app u
      and app (TCon (n, [x])) = arg x ^ " " ^ n
        | app (TCon (n, xs as _ :: _ :: _)) =
            "(" ^ String.concatWith ", " (List.map arrow xs) ^ ") " ^ n
        | app u = atom u
      and arg (u as TArrow _) = "(" ^ arrow u ^ ")"
        | arg (u as TTuple _) = "(" ^ arrow u ^ ")"
        | arg u = app u
      and atom (TVar n) = nameOf n
        | atom (TCon (n, [])) = n
        | atom (u as TCon _) = app u
        | atom (TRecord (fs0, tail0)) =
            let
              val (fs, tail) = flat (fs0, tail0)
              val body = String.concatWith ", "
                           (List.map (fn (l, t) => l ^ ":" ^ arrow t) fs)
              val dots = case tail of
                             NONE => ""
                           | SOME _ => if null fs then "..." else ", ..."
            in "{" ^ body ^ dots ^ "}" end
        | atom u = "(" ^ arrow u ^ ")"
    in
      arrow t0
    end

  (* ===================== type schemes & base env ===================== *)
  datatype scheme = Forall of int list * ty
  datatype entry  = Val of scheme | Con of scheme   (* Con = value constructor *)
  type venv = (string * entry) list

  fun tv n = TVar n
  val tINT = TCon ("int", [])      val tBOOL = TCon ("bool", [])
  val tSTR = TCon ("string", [])   val tUNIT = TCon ("unit", [])
  val tEXN = TCon ("exn", [])      val tCHAR = TCon ("char", [])
  val tWORD = TCon ("word", [])    val tREAL = TCon ("real", [])
  val tORDER = TCon ("order", [])
  fun tList t = TCon ("list", [t])
  fun tOpt t = TCon ("option", [t])
  fun arr (a, b) = TArrow (a, b)
  fun pair (a, b) = TTuple [a, b]

  (* quantified variables in hand-written schemes use negative ids so they can
     never alias the non-negative ids produced by `fresh` during inference. *)
  val a = ~1 and b = ~2 and c = ~3
  fun mono t = Forall ([], t)
  fun vM t = Val (mono t)                 (* monomorphic value *)
  fun vP qs t = Val (Forall (qs, t))      (* polymorphic value *)
  fun cM t = Con (mono t)                 (* monomorphic constructor *)
  fun cP qs t = Con (Forall (qs, t))      (* polymorphic constructor *)

  val env0 : venv =
    [ (* arithmetic (overloaded numeric operators default to int) *)
      ("+", vM (arr (pair (tINT, tINT), tINT)))
    , ("-", vM (arr (pair (tINT, tINT), tINT)))
    , ("*", vM (arr (pair (tINT, tINT), tINT)))
    , ("div", vM (arr (pair (tINT, tINT), tINT)))
    , ("mod", vM (arr (pair (tINT, tINT), tINT)))
    , ("~", vM (arr (tINT, tINT)))
    , ("abs", vM (arr (tINT, tINT)))
      (* comparisons default to int *)
    , ("<", vM (arr (pair (tINT, tINT), tBOOL)))
    , (">", vM (arr (pair (tINT, tINT), tBOOL)))
    , ("<=", vM (arr (pair (tINT, tINT), tBOOL)))
    , (">=", vM (arr (pair (tINT, tINT), tBOOL)))
      (* polymorphic equality (eqtype restriction not enforced) *)
    , ("=", vP [a] (arr (pair (tv a, tv a), tBOOL)))
    , ("<>", vP [a] (arr (pair (tv a, tv a), tBOOL)))
      (* strings *)
    , ("^", vM (arr (pair (tSTR, tSTR), tSTR)))
    , ("size", vM (arr (tSTR, tINT)))
    , ("concat", vM (arr (tList tSTR, tSTR)))
    , ("implode", vM (arr (tList tCHAR, tSTR)))
    , ("explode", vM (arr (tSTR, tList tCHAR)))
    , ("str", vM (arr (tCHAR, tSTR)))
    , ("ord", vM (arr (tCHAR, tINT)))
    , ("chr", vM (arr (tINT, tCHAR)))
    , ("substring", vM (arr (TTuple [tSTR, tINT, tINT], tSTR)))
      (* booleans *)
    , ("not", vM (arr (tBOOL, tBOOL)))
      (* combinators *)
    , ("o", vP [a, b, c]
        (arr (pair (arr (tv b, tv c), arr (tv a, tv b)), arr (tv a, tv c))))
      (* lists *)
    , ("@", vP [a] (arr (pair (tList (tv a), tList (tv a)), tList (tv a))))
    , ("map", vP [a, b]
        (arr (arr (tv a, tv b), arr (tList (tv a), tList (tv b)))))
    , ("rev", vP [a] (arr (tList (tv a), tList (tv a))))
    , ("length", vP [a] (arr (tList (tv a), tINT)))
    , ("hd", vP [a] (arr (tList (tv a), tv a)))
    , ("tl", vP [a] (arr (tList (tv a), tList (tv a))))
    , ("null", vP [a] (arr (tList (tv a), tBOOL)))
    , ("app", vP [a] (arr (arr (tv a, tUNIT), arr (tList (tv a), tUNIT))))
    , ("foldl", vP [a, b]
        (arr (arr (pair (tv a, tv b), tv b), arr (tv b, arr (tList (tv a), tv b)))))
    , ("foldr", vP [a, b]
        (arr (arr (pair (tv a, tv b), tv b), arr (tv b, arr (tList (tv a), tv b)))))
      (* options *)
    , ("valOf", vP [a] (arr (tOpt (tv a), tv a)))
    , ("isSome", vP [a] (arr (tOpt (tv a), tBOOL)))
      (* misc *)
    , ("ignore", vP [a] (arr (tv a, tUNIT)))
    , ("print", vM (arr (tSTR, tUNIT)))
      (* common qualified basis functions used in examples *)
    , ("Int.toString", vM (arr (tINT, tSTR)))
    , ("Int.fromString", vM (arr (tSTR, tOpt tINT)))
    , ("Int.max", vM (arr (pair (tINT, tINT), tINT)))
    , ("Int.min", vM (arr (pair (tINT, tINT), tINT)))
    , ("Bool.toString", vM (arr (tBOOL, tSTR)))
    , ("String.size", vM (arr (tSTR, tINT)))
    , ("List.map", vP [a, b]
        (arr (arr (tv a, tv b), arr (tList (tv a), tList (tv b)))))
    , ("List.length", vP [a] (arr (tList (tv a), tINT)))
    , ("List.rev", vP [a] (arr (tList (tv a), tList (tv a))))
      (* value constructors *)
    , ("true", cM tBOOL)
    , ("false", cM tBOOL)
    , ("nil", cP [a] (tList (tv a)))
    , ("::", cP [a] (arr (pair (tv a, tList (tv a)), tList (tv a))))
    , ("SOME", cP [a] (arr (tv a, tOpt (tv a))))
    , ("NONE", cP [a] (tOpt (tv a)))
    , ("LESS", cM tORDER)
    , ("EQUAL", cM tORDER)
    , ("GREATER", cM tORDER)
      (* built-in exception constructors *)
    , ("Fail", cM (arr (tSTR, tEXN)))
    , ("Empty", cM tEXN)
    , ("Subscript", cM tEXN)
    , ("Match", cM tEXN)
    , ("Bind", cM tEXN)
    , ("Div", cM tEXN)
    , ("Overflow", cM tEXN)
    , ("Size", cM tEXN) ]

  (* ---- base type-constructor environment (name -> arity / synonym) ---- *)
  (* `Named` is a type of its own under its internal name; `Synonym` is an
     already converted body, with TVar ~1, TVar ~2, ... for its parameters. *)
  datatype tydef = Named of string | Synonym of ty
  type tycondef = { arity : int, def : tydef }
  val paramVars = List.map (fn n => TVar n)
  fun paramIds n = List.tabulate (n, fn i => ~(i + 1))

  (* A user datatype is distinct from every other type, even one of the same
     name, so its internal TCon name carries a serial number behind a NUL (which
     no source identifier contains). `plain` removes it again for the outside. *)
  fun stampName (name, n) = name ^ "\000" ^ Int.toString n
  fun plainName name =
    Substring.string (Substring.takel (fn c => c <> #"\000") (Substring.full name))
  fun plain t =
    case t of
        TVar n => TVar n
      | TCon (con, xs) => TCon (plainName con, List.map plain xs)
      | TArrow (x, y) => TArrow (plain x, plain y)
      | TTuple xs => TTuple (List.map plain xs)
      | TRecord (fs, tail) =>
          TRecord (List.map (fn (l, t) => (l, plain t)) fs, Option.map plain tail)
  val showTy = tyToString o plain
  val baseTyEnv : (string * tycondef) list =
    [ ("int", {arity=0, def=Named "int"}), ("word", {arity=0, def=Named "word"})
    , ("real", {arity=0, def=Named "real"}), ("char", {arity=0, def=Named "char"})
    , ("string", {arity=0, def=Named "string"}), ("bool", {arity=0, def=Named "bool"})
    , ("unit", {arity=0, def=Named "unit"}), ("exn", {arity=0, def=Named "exn"})
    , ("order", {arity=0, def=Named "order"})
    , ("list", {arity=1, def=Named "list"}), ("option", {arity=1, def=Named "option"}) ]

  (* ===================== the inference engine ===================== *)
  (* All mutable state is local to one engine; elaborate/typeOf/typeAt each
     build a fresh engine so calls are independent and pure to the caller. *)
  fun makeEngine () =
    let
      val subst = ref ([] : (int * ty) list)
      val ctr = ref 0
      val stamps = ref 0
      val diags = ref ([] : (span * string) list)
      val collected = ref ([] : (span * ty) list)
      val tyEnv = ref baseTyEnv
      val tvMap = ref ([] : (string * ty) list)   (* annotation tyvar scope *)

      fun fresh () = let val n = !ctr in ctr := n + 1; TVar n end
      fun freshCon name =
        let val n = !stamps in stamps := n + 1; stampName (name, n) end

      fun lookupS n = List.find (fn (m, _) => m = n) (!subst)
      fun resolve t =
        case t of
            TVar n => (case lookupS n of SOME (_, u) => resolve u | NONE => TVar n)
          | TCon (con, xs) => TCon (con, List.map resolve xs)
          | TArrow (x, y) => TArrow (resolve x, resolve y)
          | TTuple xs => TTuple (List.map resolve xs)
          | TRecord (fs, tail) =>
              TRecord (List.map (fn (l, t) => (l, resolve t)) fs,
                       Option.map resolve tail)
      fun bindV n t = subst := (n, t) :: !subst

      fun occurs n t =
        case resolve t of
            TVar m => m = n
          | TCon (_, xs) => List.exists (occurs n) xs
          | TArrow (x, y) => occurs n x orelse occurs n y
          | TTuple xs => List.exists (occurs n) xs
          | TRecord (fs, tail) =>
              List.exists (fn (_, t) => occurs n t) fs
              orelse (case tail of SOME t => occurs n t | NONE => false)

      fun err sp msg = diags := (sp, msg) :: !diags

      (* flatten a record's tail so we work with (fields, NONE | SOME (TVar r)) *)
      fun flatten (fs, NONE) = (fs, NONE)
        | flatten (fs, SOME t) =
            (case resolve t of
                 TRecord (fs2, tl2) => flatten (fs @ fs2, tl2)
               | TVar n => (fs, SOME (TVar n))
               | _ => (fs, NONE))

      fun bindRow sp rv t =
        case resolve rv of
            TVar n => if occurs n t then err sp "circular record type"
                      else bindV n t
          | other => unify sp other t

      and unify sp t1 t2 =
        let val t1 = resolve t1 and t2 = resolve t2 in
          case (t1, t2) of
              (TVar n, TVar m) => if n = m then () else bindV n t2
            | (TVar n, _) =>
                if occurs n t2 then err sp "circular type (occurs check)"
                else bindV n t2
            | (_, TVar n) =>
                if occurs n t1 then err sp "circular type (occurs check)"
                else bindV n t1
            | (TCon (c1, xs), TCon (c2, ys)) =>
                if c1 = c2 andalso length xs = length ys
                then ListPair.app (fn (x, y) => unify sp x y) (xs, ys)
                else err sp ("type mismatch: " ^ showTy t1
                             ^ " vs " ^ showTy t2)
            | (TArrow (x1, y1), TArrow (x2, y2)) =>
                (unify sp x1 x2; unify sp y1 y2)
            | (TTuple xs, TTuple ys) =>
                if length xs = length ys
                then ListPair.app (fn (x, y) => unify sp x y) (xs, ys)
                else err sp ("type mismatch: " ^ showTy t1
                             ^ " vs " ^ showTy t2)
            | (TRecord r1, TRecord r2) => unifyRec sp r1 r2
            | _ => err sp ("type mismatch: " ^ showTy t1
                           ^ " vs " ^ showTy t2)
        end

      and unifyRec sp (fs1, tl1) (fs2, tl2) =
        let
          val (f1, t1) = flatten (fs1, tl1)
          val (f2, t2) = flatten (fs2, tl2)
          fun findF l fs = List.find (fn (l', _) => l' = l) fs
          fun hasL l fs = List.exists (fn (l', _) => l' = l) fs
          (* unify the types of shared labels *)
          val () = List.app
                     (fn (l, t) => case findF l f2 of
                                       SOME (_, t') => unify sp t t'
                                     | NONE => ()) f1
          val only1 = List.filter (fn (l, _) => not (hasL l f2)) f1
          val only2 = List.filter (fn (l, _) => not (hasL l f1)) f2
          fun mismatch () =
            err sp ("record field mismatch: " ^ showTy (TRecord (f1, t1))
                    ^ " vs " ^ showTy (TRecord (f2, t2)))
          fun sameRow (r1, r2) =
            case (resolve r1, resolve r2) of
                (TVar n, TVar m) => n = m
              | _ => false
        in
          case (t1, t2) of
              (NONE, NONE) =>
                if null only1 andalso null only2 then ()
                else mismatch ()
            | (NONE, SOME r2) =>
                if null only2 then bindRow sp r2 (TRecord (only1, NONE))
                else err sp "record is missing required fields"
            | (SOME r1, NONE) =>
                if null only1 then bindRow sp r1 (TRecord (only2, NONE))
                else err sp "record is missing required fields"
            | (SOME r1, SOME r2) =>
                if sameRow (r1, r2) then
                  (* the same unknown fields on both sides: extending the row
                     would extend both records and never bring them together *)
                  if null only1 andalso null only2 then () else mismatch ()
                else
                  let val r = fresh () in
                    bindRow sp r1 (TRecord (only2, SOME r));
                    bindRow sp r2 (TRecord (only1, SOME r))
                  end
        end

      (* ---- free type variables, generalisation, instantiation ---- *)
      fun ftvTy t =
        case resolve t of
            TVar n => [n]
          | TCon (_, xs) => List.foldr (fn (x, acc) => unionInt (ftvTy x, acc)) [] xs
          | TArrow (x, y) => unionInt (ftvTy x, ftvTy y)
          | TTuple xs => List.foldr (fn (x, acc) => unionInt (ftvTy x, acc)) [] xs
          | TRecord (fs, tail) =>
              let val fv = List.foldr (fn ((_, t), acc) => unionInt (ftvTy t, acc)) [] fs
              in case tail of SOME t => unionInt (ftvTy t, fv) | NONE => fv end
      fun ftvScheme (Forall (qs, t)) = diffInt (ftvTy t, qs)
      fun ftvEnv env =
        List.foldr (fn ((_, e), acc) =>
            unionInt (ftvScheme (case e of Val s => s | Con s => s), acc)) [] env

      fun instantiate (Forall (qs, t)) =
        let
          val m = List.map (fn q => (q, fresh ())) qs
          fun go u =
            case resolve u of
                TVar n => (case List.find (fn (q, _) => q = n) m of
                               SOME (_, f) => f | NONE => TVar n)
              | TCon (con, xs) => TCon (con, List.map go xs)
              | TArrow (x, y) => TArrow (go x, go y)
              | TTuple xs => TTuple (List.map go xs)
              | TRecord (fs, tail) =>
                  TRecord (List.map (fn (l, t) => (l, go t)) fs, Option.map go tail)
        in go t end

      (* `scoped` is the annotation-variable scope around the declaration: a 'a
         that belongs to an enclosing declaration stays fixed in this one. *)
      fun generalize scoped env t =
        let
          val outer = List.foldr (fn ((_, u), acc) => unionInt (ftvTy u, acc)) [] scoped
        in
          Forall (diffInt (diffInt (ftvTy t, ftvEnv env), outer), resolve t)
        end

      (* fully resolve a type into the public, normalised representation *)
      fun zonk t =
        case resolve t of
            TVar n => TVar n
          | TCon (con, xs) => TCon (plainName con, List.map zonk xs)
          | TArrow (x, y) => TArrow (zonk x, zonk y)
          | TTuple xs => TTuple (List.map zonk xs)
          | TRecord (fs, tail) =>
              let
                fun fl (fs, NONE) = (fs, NONE)
                  | fl (fs, SOME t) =
                      (case resolve t of
                           TRecord (fs2, tl2) => fl (fs @ fs2, tl2)
                         | TVar n => (fs, SOME (TVar n))
                         | _ => (fs, NONE))
                val (fs', tl') = fl (fs, tail)
              in TRecord (insSortFields (List.map (fn (l, t) => (l, zonk t)) fs'), tl') end

      (* ---- convert an AST type to our `ty` ---- *)
      fun lookupTyEnv name = List.find (fn (n, _) => n = name) (!tyEnv)
      (* put the arguments of a synonym in place of its parameters *)
      fun substParams targs t =
        case t of
            TVar n => if n < 0 then List.nth (targs, ~n - 1) else t
          | TCon (con, xs) => TCon (con, List.map (substParams targs) xs)
          | TArrow (x, y) => TArrow (substParams targs x, substParams targs y)
          | TTuple xs => TTuple (List.map (substParams targs) xs)
          | TRecord (fs, tail) =>
              TRecord (List.map (fn (l, t) => (l, substParams targs t)) fs,
                       Option.map (substParams targs) tail)
      fun convTy sp tvf aty =
        case aty of
            TyVar v => tvf v
          | TyTuple ts =>
              (case ts of [] => tUNIT | _ => TTuple (List.map (convTy sp tvf) ts))
          | TyArrow (x, y) => TArrow (convTy sp tvf x, convTy sp tvf y)
          | TyRecord fs =>
              TRecord (insSortFields (List.map (fn (l, t) => (l, convTy sp tvf t)) fs), NONE)
          | TyCon (args, name) =>
              let val targs = List.map (convTy sp tvf) args in
                case lookupTyEnv name of
                    SOME (_, {arity, def = Synonym body}) =>
                      if arity = length targs then substParams targs body
                      else (err sp ("type constructor " ^ name ^ " arity mismatch");
                            TCon (name, targs))
                  | SOME (_, {arity, def = Named con}) =>
                      (if arity = length targs then ()
                       else err sp ("type constructor " ^ name ^ " arity mismatch");
                       TCon (con, targs))
                  | NONE =>
                      (err sp ("unknown type constructor: " ^ name);
                       TCon (name, targs))
              end

      (* the type variables a declaration binds, as TVar ~1, TVar ~2, ... *)
      fun boundVar sp tyvars =
        let val m = ListPair.zip (tyvars, paramVars (paramIds (length tyvars)))
        in fn v => case List.find (fn (n, _) => n = v) m of
                       SOME (_, t) => t
                     | NONE => (err sp ("unbound type variable " ^ v); fresh ())
        end

      (* A synonym body means what it means here, at the declaration: convert it
         before any of the names being declared are in scope. *)
      fun convSynonyms sp binds =
        List.map (fn (params, name, body) =>
                    (name, { arity = length params,
                             def = Synonym (convTy sp (boundVar sp params) body) }))
          binds

      (* annotation conversion: tyvars are scoped via tvMap to the outermost
         declaration that has mentioned them so far (see inferDec). *)
      fun convAnnot sp aty =
        let
          fun tvf v =
            case List.find (fn (n, _) => n = v) (!tvMap) of
                SOME (_, t) => t
              | NONE => let val t = fresh () in tvMap := (v, t) :: !tvMap; t end
        in convTy sp tvf aty end

      (* ---- literals ---- *)
      fun litTy (LInt _) = tINT
        | litTy (LWord _) = tWORD
        | litTy (LReal _) = tREAL
        | litTy (LChar _) = tCHAR
        | litTy (LString _) = tSTR

      fun lookupV env x = List.find (fn (y, _) => y = x) env
      fun schemeOf (Val s) = s | schemeOf (Con s) = s

      (* ===================== expression inference ===================== *)
      fun inferExp env e =
        let
          val sp = expSpan e
          val t = inferNode env sp (expNode e)
          val () = collected := (sp, t) :: !collected
        in t end

      and inferNode env sp node =
        case node of
            ELit l => litTy l
          | EVar x =>
              (case lookupV env x of
                   SOME (_, ent) => instantiate (schemeOf ent)
                 | NONE => (err sp ("unbound identifier: " ^ x); fresh ()))
          | ETuple [] => tUNIT
          | ETuple es => TTuple (List.map (inferExp env) es)
          | EList es =>
              let val a = fresh ()
              in List.app (fn e => unify sp a (inferExp env e)) es; tList a end
          | ERecord fs =>
              TRecord (insSortFields
                         (List.map (fn (l, e) => (l, inferExp env e)) fs), NONE)
          | ESelector lab =>
              let val fld = fresh () and row = fresh ()
              in TArrow (TRecord ([(lab, fld)], SOME row), fld) end
          | ESeq es =>
              (case es of
                   [] => tUNIT
                 | _ => List.last (List.map (inferExp env) es))
          | EApp (f, x) =>
              let val tf = inferExp env f
                  val tx = inferExp env x
                  val rt = fresh ()
              in unify sp tf (TArrow (tx, rt)); rt end
          | EInfix (opr, l, r) =>
              (case lookupV env opr of
                   NONE => (err sp ("unbound identifier: " ^ opr);
                            ignore (inferExp env l); ignore (inferExp env r); fresh ())
                 | SOME (_, ent) =>
                     let val tl = inferExp env l
                         val tr = inferExp env r
                         val rt = fresh ()
                     in unify sp (instantiate (schemeOf ent))
                                 (TArrow (TTuple [tl, tr], rt));
                        rt end)
          | ETyped (e, aty) =>
              let val t = inferExp env e
                  val at = convAnnot sp aty
              in unify sp t at; at end
          | EAndalso (x, y) =>
              (unify sp (inferExp env x) tBOOL;
               unify sp (inferExp env y) tBOOL; tBOOL)
          | EOrelse (x, y) =>
              (unify sp (inferExp env x) tBOOL;
               unify sp (inferExp env y) tBOOL; tBOOL)
          | EIf (cc, th, el) =>
              let val () = unify sp (inferExp env cc) tBOOL
                  val tt = inferExp env th
                  val te = inferExp env el
              in unify sp tt te; tt end
          | EWhile (cc, body) =>
              (unify sp (inferExp env cc) tBOOL; ignore (inferExp env body); tUNIT)
          | ERaise e =>
              (unify sp (inferExp env e) tEXN; fresh ())
          | EHandle (e, arms) =>
              let val t = inferExp env e
              in List.app (fn (p, he) =>
                    let val (pt, bs) = inferPat env p
                    in unify sp pt tEXN; unify sp (inferExp (bs @ env) he) t end) arms;
                 t end
          | ECase (scrut, arms) =>
              let val ts = inferExp env scrut
                  val res = fresh ()
              in List.app (fn (p, be) =>
                    let val (pt, bs) = inferPat env p
                    in unify sp pt ts; unify sp (inferExp (bs @ env) be) res end) arms;
                 res end
          | EFn arms =>
              let val argT = fresh () and resT = fresh ()
              in List.app (fn (p, be) =>
                    let val (pt, bs) = inferPat env p
                    in unify sp pt argT; unify sp (inferExp (bs @ env) be) resT end) arms;
                 TArrow (argT, resT) end
          | ELet (ds, body) =>
              let val outerTys = !tyEnv
                  val (env', _) = inferDecs false env ds
                  val t = inferExp env' body
              in tyEnv := outerTys; t end

      (* ===================== pattern inference ===================== *)
      (* returns (type, variable bindings) *)
      and inferPat env p =
        let val sp = patSpan p in
          case patNode p of
              PWild => (fresh (), [])
            | PVar x =>
                (case lookupV env x of
                     SOME (_, Con s) =>
                       let val t = instantiate s
                       in case resolve t of
                              TArrow _ =>
                                (err sp ("constructor " ^ x ^ " needs an argument");
                                 (fresh (), []))
                            | _ => (t, [])
                       end
                   | _ => let val tA = fresh () in (tA, [(x, Val (Forall ([], tA)))]) end)
            | PLit l => (litTy l, [])
            | PTuple [] => (tUNIT, [])
            | PTuple ps =>
                let val prs = List.map (inferPat env) ps
                in (TTuple (List.map #1 prs), List.concat (List.map #2 prs)) end
            | PList ps =>
                let val a = fresh ()
                    val prs = List.map (inferPat env) ps
                in List.app (fn (t, _) => unify sp a t) prs;
                   (tList a, List.concat (List.map #2 prs)) end
            | PRecord (fs, flex) =>
                let val prs = List.map (fn (l, p) =>
                                 let val (t, bs) = inferPat env p in ((l, t), bs) end) fs
                    val tail = if flex then SOME (fresh ()) else NONE
                in (TRecord (insSortFields (List.map #1 prs), tail),
                    List.concat (List.map #2 prs)) end
            | PCon (con, p) =>
                (case lookupV env con of
                     SOME (_, Con s) =>
                       let val (at, bs) = inferPat env p
                           val res = fresh ()
                       in unify sp (instantiate s) (TArrow (at, res)); (res, bs) end
                   | _ => (err sp ("unbound constructor: " ^ con);
                           let val (_, bs) = inferPat env p in (fresh (), bs) end))
            | PInfix (con, l, r) =>
                (case lookupV env con of
                     SOME (_, Con s) =>
                       let val (lt, bl) = inferPat env l
                           val (rt, br) = inferPat env r
                           val res = fresh ()
                       in unify sp (instantiate s) (TArrow (TTuple [lt, rt], res));
                          (res, bl @ br) end
                   | _ => (err sp ("unbound constructor: " ^ con);
                           let val (_, bl) = inferPat env l
                               val (_, br) = inferPat env r
                           in (fresh (), bl @ br) end))
            | PTyped (p, aty) =>
                let val (t, bs) = inferPat env p
                    val at = convAnnot sp aty
                in unify sp t at; (at, bs) end
            | PAs (x, p) =>
                let val (t, bs) = inferPat env p
                in (t, (x, Val (Forall ([], t))) :: bs) end
        end

      (* ===================== declaration inference ===================== *)
      (* returns (extended env, top-level (span, ty) records when `top`) *)
      and inferDecs top env [] = (env, [])
        | inferDecs top env (d :: ds) =
            let val (env1, r1) = inferDec top env d
                val (env2, r2) = inferDecs top env1 ds
            in (env2, r1 @ r2) end

      and inferDec top env d =
        let
          val dsp = decSpan d
          (* Annotation variables of the enclosing declarations stay visible and
             fixed in here; those first mentioned in here end with it. *)
          val scoped = !tvMap
          (* close a val declaration: generalise its bindings over env *)
          fun closeVal tmp =
            List.foldl (fn ((p, tp, bs), (env', recs)) =>
                (List.map (fn (x, ent) =>
                    (x, Val (generalize scoped env (case ent of
                        Val (Forall (_, t)) => t | Con (Forall (_, t)) => t)))) bs @ env',
                 if top then recs @ [(patSpan p, zonk tp)] else recs))
              (env, []) tmp
          val result =
          case decNode d of
              DVal (_, binds, false) =>
                (* the bindings are simultaneous: no expression sees them *)
                closeVal (List.map (fn (p, e) =>
                    let val te = inferExp env e
                        val (tp, bs) = inferPat env p
                        val () = unify (expSpan e) tp te
                    in (p, tp, bs) end) binds)
            | DVal (_, binds, true) =>
                (* val rec: bind names monomorphically, infer, then generalise *)
                let
                  (* like inferPat, but a name is bound even if it is a
                     constructor in env *)
                  fun recPat p =
                    case patNode p of
                        PVar x => let val a = fresh ()
                                  in (a, [(x, Val (Forall ([], a)))]) end
                      | PTyped (p', aty) =>
                          let val (t, bs) = recPat p'
                          in unify (patSpan p) t (convAnnot (patSpan p) aty); (t, bs) end
                      | PAs (x, p') =>
                          let val (t, bs) = recPat p'
                          in (t, (x, Val (Forall ([], t))) :: bs) end
                      | _ => inferPat env p
                  fun isFn e = case expNode e of
                                   EFn _ => true
                                 | ETyped (e', _) => isFn e'
                                 | _ => false
                  val tmp = List.map (fn (p, _) =>
                              let val (tp, bs) = recPat p in (p, tp, bs) end) binds
                  val env1 = List.foldl (fn ((_, _, bs), env) => bs @ env) env tmp
                  val () = ListPair.app (fn ((_, e), (_, tp, _)) =>
                              (if isFn e then ()
                               else err (expSpan e) "val rec needs a fn expression";
                               unify (expSpan e) tp (inferExp env1 e))) (binds, tmp)
                in closeVal tmp end
            | DFun (_, funs) =>
                let
                  val tmp = List.map (fn (nm, cls) => (nm, cls, fresh ())) funs
                  val env1 = List.foldl (fn ((nm, _, a), env) =>
                                (nm, Val (Forall ([], a))) :: env) env tmp
                  val () = List.app (fn (_, cls, a) =>
                      List.app (fn {pats, ret, body} =>
                          let val prs = List.map (inferPat env1) pats
                              val bs = List.concat (List.map #2 prs)
                              val tbody = inferExp (bs @ env1) body
                              val () = case ret of
                                           SOME aty => unify (expSpan body) tbody (convAnnot dsp aty)
                                         | NONE => ()
                              val fnTy = List.foldr (fn ((pt, _), acc) => TArrow (pt, acc))
                                                    tbody prs
                          in unify dsp a fnTy end) cls) tmp
                  val (genEnv, recs) =
                    List.foldl (fn ((nm, _, a), (env, recs)) =>
                        ((nm, Val (generalize scoped env (resolve a))) :: env,
                         if top then recs @ [(dsp, zonk a)] else recs)) (env, []) tmp
                in (genEnv, recs) end
            | DType binds =>
                (tyEnv := List.rev (convSynonyms dsp binds) @ !tyEnv;
                 (env, []))
            | DDatatype (dbs, withs) =>
                let
                  val () = List.app (fn {tyvars, name, cons = _} =>
                              tyEnv := (name, {arity = length tyvars,
                                               def = Named (freshCon name)}) :: !tyEnv) dbs
                  val () = tyEnv := List.rev (convSynonyms dsp withs) @ !tyEnv
                  val consEntries = List.concat (List.map (fn {tyvars, name, cons} =>
                      let
                        val qids = paramIds (length tyvars)
                        val tvf = boundVar dsp tyvars
                        val con = case lookupTyEnv name of
                                      SOME (_, {def = Named con, ...}) => con
                                    | _ => name
                        val resTy = TCon (con, paramVars qids)
                      in
                        List.map (fn (con, tyopt) =>
                            case tyopt of
                                NONE => (con, Con (Forall (qids, resTy)))
                              | SOME aty =>
                                  (con, Con (Forall (qids, arr (convTy dsp tvf aty, resTy)))))
                          cons
                      end) dbs)
                in (consEntries @ env, []) end
            | DException ebs =>
                let
                  val entries = List.map (fn (con, tyopt) =>
                      case tyopt of
                          NONE => (con, Con (mono tEXN))
                        | SOME aty => (con, Con (mono (arr (convAnnot dsp aty, tEXN)))))
                    ebs
                in (entries @ env, []) end
            | DLocal (d1, d2) =>
                (* declarations in d1 are visible in d2; only d2 escapes *)
                let
                  (* environments only grow at the front: move what `inner`
                     gained on becoming `out` over to `outer` *)
                  fun export (outer, inner, out) =
                    List.take (out, length out - length inner) @ outer
                  val outerTys = !tyEnv
                  val (envInner, _) = inferDecs false env d1
                  val innerTys = !tyEnv
                  val (envOut, recs) = inferDecs top envInner d2
                in
                  tyEnv := export (outerTys, innerTys, !tyEnv);
                  (export (env, envInner, envOut), recs)
                end
            | DOpen _ => (env, [])
            | DInfix _ => (env, [])
            | DInfixr _ => (env, [])
            | DNonfix _ => (env, [])
            | DStructure _ => (env, [])    (* modules deferred *)
            | DSignature _ => (env, [])
            | DFunctor _ => (env, [])
        in tvMap := scoped; result end

      fun inferProgram prog = inferDecs true env0 prog
    in
      { inferExp = fn e => inferExp env0 e,
        inferProgram = inferProgram,
        zonk = zonk,
        diags = diags,
        collected = collected }
    end

  (* ===================== public API ===================== *)
  (* `Chr`: the vendored lexer raises it, not `Lex`, for an escape such as \999
     that names no character. *)
  fun typeOf s =
    (let
       val eng = makeEngine ()
       val e = Parser.parseExp s
       val t = #inferExp eng e
     in
       if null (!(#diags eng)) then SOME (#zonk eng t) else NONE
     end)
    handle Parser.Parse _ => NONE | Lexer.Lex _ => NONE | Chr => NONE

  fun elaborate s =
    (let
       val eng = makeEngine ()
       val prog = Parser.parseString s
       val (_, recs) = #inferProgram eng prog
     in
       { types = recs, diagnostics = List.rev (!(#diags eng)) }
     end)
    handle Parser.Parse m => { types = [], diagnostics = [(Pos.zero, "parse error: " ^ m)] }
         | Lexer.Lex m => { types = [], diagnostics = [(Pos.zero, "lex error: " ^ m)] }
         | Chr => { types = [], diagnostics = [(Pos.zero, "lex error: escape out of range")] }

  fun posLe (p1 : pos) (p2 : pos) =
    #line p1 < #line p2 orelse (#line p1 = #line p2 andalso #col p1 <= #col p2)
  fun posLt (p1 : pos) (p2 : pos) =
    #line p1 < #line p2 orelse (#line p1 = #line p2 andalso #col p1 < #col p2)
  fun spanContains ({lo, hi} : span) (p : pos) = posLe lo p andalso posLt p hi
  fun spanWidth ({lo, hi} : span) =
    (#line hi - #line lo) * 1000000 + (#col hi - #col lo)

  fun typeAt s p =
    (let
       val eng = makeEngine ()
       val prog = Parser.parseString s
       val _ = #inferProgram eng prog
       val items = List.map (fn (sp, t) => (sp, #zonk eng t)) (!(#collected eng))
       val hits = List.filter (fn (sp, _) => spanContains sp p) items
     in
       case hits of
           [] => NONE
         | first :: rest =>
             SOME (#2 (List.foldl (fn (x, best) =>
                         if spanWidth (#1 x) < spanWidth (#1 best) then x else best)
                       first rest))
     end)
    handle Parser.Parse _ => NONE | Lexer.Lex _ => NONE | Chr => NONE
end
