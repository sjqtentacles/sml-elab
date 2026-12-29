(* Tests for sml-elab: golden principal-type vectors for the Core subset, plus
   program-level elaboration (top-level binding types), diagnostics with source
   spans, and type-at-position queries. Reference types are the principal types
   computed by hand; they are byte-identical under MLton and Poly/ML. *)

structure Tests =
struct
  open Harness

  (* principal type of an expression, rendered canonically *)
  fun ty s = case Elab.typeOf s of
                 SOME t => Elab.tyToString t
               | NONE => "<none>"
  fun checkTy name (s, expected) = checkString name (expected, ty s)

  (* top-level binding types of a program, in source order *)
  fun topTys s = List.map (fn (_, t) => Elab.tyToString t) (#types (Elab.elaborate s))

  fun diags s = #diagnostics (Elab.elaborate s)
  fun anyDiag sub s =
    List.exists (fn (_, m) => String.isSubstring sub m) (diags s)

  fun typeAtStr (s, l, c) =
    case Elab.typeAt s (Pos.mkPos (l, c)) of
        SOME t => Elab.tyToString t
      | NONE => "<none>"

  fun runAll () =
    let
      val () = section "Identity, abstraction and combinators"
      val () = checkTy "identity"        ("fn x => x", "'a -> 'a")
      val () = checkTy "const"           ("fn x => fn y => x", "'a -> 'b -> 'a")
      val () = checkTy "apply"           ("fn f => fn x => f x", "('a -> 'b) -> 'a -> 'b")
      val () = checkTy "compose (manual)"
                 ("fn f => fn g => fn x => f (g x)",
                  "('a -> 'b) -> ('c -> 'a) -> 'c -> 'b")
      val () = checkTy "flip-ish"
                 ("fn f => fn x => fn y => f y x",
                  "('a -> 'b -> 'c) -> 'b -> 'a -> 'c")
      val () = checkTy "self-app is untypable" ("fn x => x x", "<none>")

      val () = section "Literals"
      val () = checkTy "int"    ("42", "int")
      val () = checkTy "string" ("\"hi\"", "string")
      val () = checkTy "char"   ("#\"a\"", "char")
      val () = checkTy "real"   ("1.5", "real")
      val () = checkTy "bool"   ("true", "bool")
      val () = checkTy "unit"   ("()", "unit")

      val () = section "Tuples, lists, options"
      val () = checkTy "pair"        ("(1, true)", "int * bool")
      val () = checkTy "triple"      ("(1, \"a\", #\"x\")", "int * string * char")
      val () = checkTy "dup pair"    ("fn x => (x, x)", "'a -> 'a * 'a")
      val () = checkTy "int list"    ("[1,2,3]", "int list")
      val () = checkTy "empty list"  ("[]", "'a list")
      val () = checkTy "singleton fn"("fn x => [x]", "'a -> 'a list")
      val () = checkTy "cons chain"  ("1 :: 2 :: nil", "int list")
      val () = checkTy "cons fn"     ("fn x => x :: []", "'a -> 'a list")
      val () = checkTy "list of pairs" ("[(1,true)]", "(int * bool) list")
      val () = checkTy "nested list" ("[[1],[2]]", "int list list")
      val () = checkTy "SOME"        ("SOME 1", "int option")
      val () = checkTy "NONE"        ("NONE", "'a option")
      val () = checkTy "SOME fn"     ("fn x => SOME x", "'a -> 'a option")

      val () = section "Records, fields and selectors"
      val () = checkTy "record"      ("{a=1, b=true}", "{a:int, b:bool}")
      val () = checkTy "record sorted"("{b=true, a=1}", "{a:int, b:bool}")
      val () = checkTy "selector"    ("#a", "{a:'a, ...} -> 'a")
      val () = checkTy "selector use"("fn r => #x r + 1", "{x:int, ...} -> int")
      val () = checkTy "two selectors"
                 ("fn r => (#x r, #y r)", "{x:'a, y:'b, ...} -> 'a * 'b")
      val () = checkTy "flexible pat"
                 ("fn {a=x, ...} => x", "{a:'a, ...} -> 'a")
      val () = checkTy "closed record pat"
                 ("fn {a=x, b=y} => (y, x)", "{a:'a, b:'b} -> 'b * 'a")

      val () = section "Numeric record labels (ordering, overflow-proof)"
      (* numeric labels sort numerically, not lexically (10 after 2) *)
      val () = checkTy "numeric labels sort numerically"
                 ("{1=true, 2=\"s\", 10=1}", "{1:bool, 2:string, 10:int}")
      (* numeric labels sort before alphabetic labels *)
      val () = checkTy "numeric labels before alphabetic"
                 ("{a=true, 1=1}", "{1:int, a:bool}")
      (* a huge numeric label exceeds 32-bit Int range: must not raise
         Overflow (MLton) and must still order after a small numeric label. *)
      val () = checkTy "huge numeric label does not overflow"
                 ("{9999999999=true, 1=1}", "{1:int, 9999999999:bool}")
      (* two huge numeric labels compare numerically, not lexically *)
      val () = checkTy "two huge numeric labels order numerically"
                 ("{9999999999=1, 10000000000=true}",
                  "{9999999999:int, 10000000000:bool}")

      val () = section "let-polymorphism / generalization"
      val () = checkTy "let id used at two types"
                 ("let val id = fn x => x in (id 1, id true) end", "int * bool")
      val () = checkTy "let monomorphic use"
                 ("let val f = fn x => x + 1 in f 3 end", "int")
      val () = checkTy "lambda param not generalized"
                 ("fn id => (id 1, id true)", "<none>")

      val () = section "Operators (numeric default int), strings, equality"
      val () = checkTy "add"        ("fn x => x + 1", "int -> int")
      val () = checkTy "arith"      ("fn x => fn y => x * y + 1", "int -> int -> int")
      val () = checkTy "less"       ("fn x => x < 0", "int -> bool")
      val () = checkTy "concat"     ("fn s => s ^ \"!\"", "string -> string")
      val () = checkTy "equality"   ("fn x => fn y => x = y", "'a -> 'a -> bool")
      val () = checkTy "append"     ("fn xs => xs @ [1]", "int list -> int list")
      val () = checkTy "andalso"    ("fn x => x andalso true", "bool -> bool")
      val () = checkTy "orelse"     ("fn x => fn y => x orelse y", "bool -> bool -> bool")
      val () = checkTy "not"        ("fn x => not x", "bool -> bool")

      val () = section "Conditionals, case, fn-matches, raise/handle, while"
      val () = checkTy "if"     ("fn b => if b then 1 else 2", "bool -> int")
      val () = checkTy "case"   ("fn n => case n of 0 => true | _ => false", "int -> bool")
      val () = checkTy "fn bars"("fn 0 => true | _ => false", "int -> bool")
      val () = checkTy "raise"  ("fn e => raise e", "exn -> 'a")
      val () = checkTy "handle" ("(raise Empty) handle Empty => 0", "int")
      val () = checkTy "handle2"("1 handle _ => 2", "int")
      val () = checkTy "while"  ("fn b => while b do ()", "bool -> unit")
      val () = checkTy "seq"    ("(1; 2; true)", "bool")

      val () = section "Type annotations"
      val () = checkTy "annot exp"   ("(fn x => x) : int -> int", "int -> int")
      val () = checkTy "annot param" ("fn (x:int) => x", "int -> int")
      val () = checkTy "annot list"  ("[] : string list", "string list")
      val () = checkTy "annot record"("fn r => (r : {a:int}) ", "{a:int} -> {a:int}")

      val () = section "Library combinators (basis subset)"
      val () = checkTy "map"     ("map", "('a -> 'b) -> 'a list -> 'b list")
      val () = checkTy "foldl"   ("foldl", "('a * 'b -> 'b) -> 'b -> 'a list -> 'b")
      val () = checkTy "length"  ("length", "'a list -> int")
      val () = checkTy "compose" ("op o", "('a -> 'b) * ('c -> 'a) -> 'c -> 'b")
      val () = checkTy "map use" ("fn f => map f [1,2,3]", "(int -> 'a) -> 'a list")

      val () = section "Program-level: val / fun / val rec / mutual rec"
      val () = checkStringList "val binding"
                 (["'a -> 'a"], topTys "val id = fn x => x")
      val () = checkStringList "fun binding"
                 (["int -> int"], topTys "fun f x = x + 1")
      val () = checkStringList "curried fun"
                 (["'a -> 'b -> 'a"], topTys "fun k x y = x")
      val () = checkStringList "multi-clause"
                 (["int -> bool"], topTys "fun f 0 = true | f _ = false")
      val () = checkStringList "recursive length"
                 (["'a list -> int"],
                  topTys "fun len xs = case xs of [] => 0 | _ :: t => 1 + len t")
      val () = checkStringList "mutual recursion"
                 (["int -> bool", "int -> bool"],
                  topTys ("fun isEven n = if n = 0 then true else isOdd (n - 1)\n"
                          ^ "and isOdd n = if n = 0 then false else isEven (n - 1)"))
      val () = checkStringList "several top binds"
                 (["int", "bool", "string"],
                  topTys "val a = 1\nval b = true\nval c = \"s\"")
      val () = checkStringList "fun return annotation"
                 (["int -> int"], topTys "fun double x : int = x + x")

      val () = section "Program-level: datatype / type / exception"
      val () = checkStringList "enum datatype"
                 (["color -> int"],
                  topTys ("datatype color = Red | Green | Blue\n"
                          ^ "fun toInt c = case c of Red => 0 | Green => 1 | Blue => 2"))
      val () = checkStringList "polymorphic tree"
                 (["'a tree -> int"],
                  topTys ("datatype 'a tree = Leaf | Node of 'a tree * 'a * 'a tree\n"
                          ^ "fun size t = case t of Leaf => 0 | Node (l,_,r) => size l + 1 + size r"))
      val () = checkStringList "datatype constructor as value"
                 (["int -> int option"],
                  topTys "fun wrap x = SOME (x + 1)")
      val () = checkStringList "type synonym expands"
                 (["int * int"],
                  topTys "type intpair = int * int\nval q : intpair = (1, 2)")
      val () = checkStringList "exception with arg"
                 (["int -> 'a"],
                  topTys "exception Bad of int\nfun f n = raise (Bad n)")

      val () = section "Diagnostics (returned, not raised)"
      val () = checkInt "well-typed program has no diagnostics"
                 (0, List.length (diags "val id = fn x => x"))
      val () = checkInt "type mismatch yields one diagnostic"
                 (1, List.length (diags "val x = true + 1"))
      val () = checkString "type mismatch span"
                 ("0:8-0:16", Pos.spanToString (#1 (hd (diags "val x = true + 1"))))
      val () = check "type mismatch message mentions mismatch"
                 (anyDiag "mismatch" "val x = true + 1")
      val () = check "unbound identifier reported"
                 (anyDiag "unbound identifier" "val x = nope + 1")
      val () = check "unbound constructor reported"
                 (anyDiag "unbound constructor" "fun f x = case x of Bogus y => 1")
      val () = check "occurs check reported"
                 (anyDiag "occurs" "val f = fn x => x x")
      val () = check "unknown type constructor reported"
                 (anyDiag "unknown type constructor" "val x : widget = 0")
      val () = check "type-constructor arity reported"
                 (anyDiag "arity" "val x : (int, int) list = []")
      val () = check "parse error becomes a diagnostic"
                 (anyDiag "error" "val val val")

      val () = section "Type-at-position"
      val () = checkString "position on true -> bool"
                 ("bool", typeAtStr ("val p = (true, 0)", 0, 9))
      val () = checkString "position on 0 -> int"
                 ("int", typeAtStr ("val p = (true, 0)", 0, 15))
      val () = checkString "position misses everything"
                 ("<none>", typeAtStr ("val p = (true, 0)", 5, 0))

      (* binding types, then the diagnostic messages *)
      fun checkProg name (s, types, messages) =
        ( checkStringList (name ^ ": types")
            (types, topTys s handle e => ["raised " ^ exnName e])
        ; checkStringList (name ^ ": diagnostics")
            (messages, List.map #2 (diags s) handle e => ["raised " ^ exnName e]) )

      val () = section "val ... and: the bindings are simultaneous"
      val () = checkProg "and sees the outer binding"
                 ("val x = 1 val x = true and y = x", ["int", "bool", "int"], [])
      val () = checkProg "and does not see its sibling"
                 ("val a = 1 and b = a", ["int", "'a"], ["unbound identifier: a"])
      val () = checkProg "both siblings are generalised"
                 ("val f = fn x => x and g = fn y => y val p = (f 1, g true, f true)",
                  ["'a -> 'a", "'a -> 'a", "int * bool * bool"], [])

      val () = section "val rec: annotated and layered binders"
      val () = checkProg "typed binder"
                 ("val rec f : int -> int = fn n => if n = 0 then 1 else n * f (n - 1)",
                  ["int -> int"], [])
      val () = checkProg "typed binder keeps its annotation"
                 ("val rec f : int -> int = fn x => x val y = f true",
                  ["int -> int", "int"], ["type mismatch: int vs bool"])
      val () = checkProg "mutual recursion, one binder typed"
                 ("val rec f : int -> bool = fn n => g n and g = fn n => f n",
                  ["int -> bool", "int -> bool"], [])
      val () = checkProg "as binder"
                 ("val rec f as g = fn x => if x then g x else 0 val y = (f true, g true)",
                  ["bool -> int", "int * int"], [])
      val () = checkProg "wildcard binder" ("val rec _ = fn x => x + 1", ["int -> int"], [])
      val () = checkProg "right-hand side is not a fn"
                 ("val rec x = 1", ["int"], ["val rec needs a fn expression"])
      val () = checkProg "annotated fn is still a fn"
                 ("val rec f = (fn x => x) : int -> int", ["int -> int"], [])

      val () = section "local: only the body escapes"
      val () = checkProg "private value stays private"
                 ("local val x = 1 in val y = x end val z = x",
                  ["int", "'a"], ["unbound identifier: x"])
      val () = checkProg "private value uncovers the outer one"
                 ("val x = true local val x = 1 in val y = x end val z = x",
                  ["bool", "int", "bool"], [])
      val () = checkProg "nested local"
                 ("local val a = 1 in local val b = a in val c = b end val d = c end val e = (c, d)",
                  ["int", "int", "int * int"], [])
      val () = checkProg "private type stays private"
                 ("local type t = int in val x : t = 1 end val y : t = 2",
                  ["int", "t"], ["unknown type constructor: t", "type mismatch: t vs int"])
      val () = checkProg "body type escapes"
                 ("local val x = 1 in type t = int end val y : t = 2", ["int"], [])

      val () = section "Scope of annotation type variables"
      val () = checkTy "same variable around an inner declaration"
                 ("fn (x : 'a) => let val z = 0 in fn (y : 'a) => (x, y) end",
                  "'a -> 'a -> 'a * 'a")
      val () = checkTy "same variable around an inner fun"
                 ("fn (x : 'a) => let fun f z = z in fn (y : 'a) => (f x, f y) end",
                  "'a -> 'a -> 'a * 'a")
      val () = checkTy "same variable inside the inner declaration"
                 ("fn (x : 'a) => let val g = fn (y : 'a) => (x, y) in g end",
                  "'a -> 'a -> 'a * 'a")
      val () = checkTy "outer variable is not generalised inside"
                 ("fn (x : 'a) => let val g = fn (y : 'a) => y in (g 1, g true) end", "<none>")
      val () = checkTy "separate inner declarations have separate variables"
                 ("let val f = fn (x : 'a) => x val g = fn (y : 'a) => [y] in (f true, g 1) end",
                  "bool * int list")
      val () = checkProg "separate top-level declarations too"
                 ("fun f (x : 'a) = x val g = fn (y : 'a) => [y] val p = f true",
                  ["'a -> 'a", "'a -> 'a list", "bool"], [])

      val () = section "Type declarations: meaning fixed where declared, scope"
      val () = checkProg "synonym keeps the meaning it had"
                 ("type t = int type u = t type t = bool val x : u = 1", ["int"], [])
      val () = checkProg "type ... and is simultaneous"
                 ("type t = int type t = bool and u = t val x : t * u = (true, 1)",
                  ["bool * int"], [])
      val () = checkProg "synonym with parameters"
                 ("type ('a, 'b) p = 'b * 'a list val x : (int, bool) p = (true, [1])",
                  ["bool * int list"], [])
      val () = checkProg "synonym inside a synonym"
                 ("type 'a p = 'a * 'a type ('a, 'b) q = 'b p * 'a val x : (int, bool) q = ((true, false), 1)",
                  ["(bool * bool) * int"], [])
      val () = checkProg "unbound variable in a synonym"
                 ("type t = 'a list", [], ["unbound type variable 'a"])
      val () = checkProg "withtype"
                 ("datatype 'a t = N | C of 'a u withtype 'a u = 'a * 'a t val x = C (1, N)",
                  ["int t"], [])
      val () = checkProg "datatype inside let does not leak"
                 ("datatype t = B val a = let datatype 'a t = A of 'a in 0 end val c : t = B",
                  ["int", "t"], [])
      val () = checkProg "synonym inside let does not leak"
                 ("type t = bool val a = let type t = int in 1 : t end val c : t = true",
                  ["int", "bool"], [])
      val () = checkProg "two datatypes of one name are different types"
                 ("datatype t = A val x = A datatype t = B val y = [x, B]",
                  ["t", "t list"], ["type mismatch: t vs t"])
      val () = checkProg "the newer datatype is usable"
                 ("datatype t = A datatype t = B of t | C val y : t = B C", ["t"], [])
      val () = checkProg "user list is not the built-in list"
                 ("datatype 'a list = L of 'a val x : int list = [1]",
                  ["int list"], ["type mismatch: int list vs int list"])

      val () = section "Lexer faults are diagnostics"
      val () = checkProg "decimal escape out of range"
                 ("val s = \"\\999\"", [], ["lex error: character code above 255"])
      val () = checkProg "decimal escape 256"
                 ("val s = \"\\256\"", [], ["lex error: character code above 255"])
      val () = checkProg "decimal escape 255" ("val s = \"\\255\"", ["string"], [])
      val () = checkProg "control escape out of range"
                 ("val s = \"\\^ \"", [], ["lex error: bad control escape"])
      val () = checkString "typeOf returns NONE"
                 ("<none>", ty "\"\\999\"" handle e => "raised " ^ exnName e)
      val () = checkString "typeAt returns NONE"
                 ("<none>", typeAtStr ("val s = \"\\999\"", 0, 9)
                            handle e => "raised " ^ exnName e)

      val () = section "Repeated names that may be constructors"
      val abc = "structure S = struct datatype t = A | B end "
      fun dups s = List.length (List.filter (String.isPrefix "duplicate" o #2)
                                  (#diagnostics (Elab.elaborate s)))
      val () = checkInt "after open, in a tuple" (0, dups (abc ^ "open S fun f (A, A) = 1 | f _ = 2"))
      val () = checkInt "after open, curried" (0, dups (abc ^ "open S fun f A A = 1 | f _ _ = 2"))
      val () = checkInt "after open, val" (0, dups (abc ^ "open S val (A, A) = (A, A)"))
      val () = checkInt "after open, fn" (0, dups (abc ^ "open S val g = fn [A, A] => 1 | _ => 2"))
      val () = checkInt "open in let"
                 (0, dups (abc ^ "fun f x = let open S in case x of (A, A) => 1 | _ => 2 end"))
      val () = checkInt "open in local"
                 (0, dups (abc ^ "local open S in fun f A A = 1 | f _ _ = 2 end"))
      val () = checkInt "a qualified name" (0, dups (abc ^ "fun f (S.A, S.A) = 1 | f _ = 2"))
      val () = checkInt "the let ends the open"
                 (1, dups (abc ^ "val a = let open S in 1 end fun f (x, x) = 1"))
      val () = checkInt "no open" (1, dups (abc ^ "fun f (x, x) = 1"))

      val () = section "Annotation type variables are rigid"
      val () = checkProg "a parameter 'a is not an int"
                 ("fun f (x : 'a) = x + 1", ["'a -> int"], ["type variable 'a cannot be int"])
      val () = checkProg "nor is a result 'a"
                 ("fun f x : 'a = x + 1", ["int -> int"], ["type variable 'a cannot be int"])
      val () = checkProg "a val binding too"
                 ("val g = fn (y : 'a) => y + 1", ["'a -> int"], ["type variable 'a cannot be int"])
      val () = checkProg "two variables stay apart"
                 ("fun f (x : 'a) (y : 'b) = [x, y]",
                  ["'a -> 'b -> 'a list"], ["type variable 'a cannot be 'b"])
      val () = checkProg "a variable with a list of itself"
                 ("fun f (x : 'a) = [x, [x]]",
                  ["'a -> 'a list"], ["type variable 'a cannot be 'a list"])
      val () = checkTy "in an expression" ("(fn x => x + 1) : 'a -> 'a", "<none>")
      val () = checkTy "a general function has a general annotation"
                 ("(fn x => x) : 'a -> 'a", "'a -> 'a")
      val () = checkProg "general where declared, any type where used"
                 ("fun f (x : 'a) : 'a list = [x] val p = (f 1, f true)",
                  ["'a -> 'a list", "int list * bool list"], [])
      val () = checkProg "val rec with a general annotation"
                 ("val rec f : 'a -> 'a = fn x => x val p = (f 1, f true)",
                  ["'a -> 'a", "int * bool"], [])
      val () = checkProg "explicit binders"
                 ("fun 'a f (x : 'a) = let val 'b g = fn (y : 'b) => (x, y) in (g 1, g true) end",
                  ["'a -> ('a * int) * ('a * bool)"], [])
      val () = checkProg "explicit binder of a val"
                 ("val 'a f = fn (x : 'a) => x + 1", ["'a -> int"], ["type variable 'a cannot be int"])
      val () = checkProg "explicit binder already in scope"
                 ("fun 'a f (x : 'a) = let val 'a g = fn (y : 'a) => y in x end",
                  ["'a -> 'a"], ["type variable 'a is already bound"])
      val () = checkProg "a variable belongs to the outermost declaration using it"
                 ("fun f z = let val g = fn (y : 'a) => y in (g 1, (z : 'a)) end",
                  ["'a -> 'a * 'a"], ["type variable 'a cannot be int"])
      val () = checkProg "but not to one that only contains the user"
                 ("fun f z = let val g = fn (y : 'a) => y in (g 1, g true) end",
                  ["'a -> int * bool"], [])
      val () = checkProg "tied to an enclosing parameter"
                 ("fun f x = let fun g (y : 'a) = x = y in g end",
                  ["'a -> 'a -> bool"], ["type variable 'a cannot be generalised here"])
      val () = checkProg "exception over an enclosing variable"
                 ("fun f (x : 'a) = let exception E of 'a in raise E x end", ["'a -> 'b"], [])
      val () = checkProg "exception over no variable in scope"
                 ("exception E of 'a", [], ["unbound type variable 'a"])

      val () = section "Syntactic restrictions"
      val () = checkTy "variable twice in a tuple pattern" ("fn (x, x) => x", "<none>")
      val () = checkTy "variable twice through as" ("fn x as x => x", "<none>")
      val () = checkTy "variable twice in a case arm" ("case (1, 2) of (x, x) => x", "<none>")
      val () = checkTy "variable twice in a handler"
                 ("let exception P of int * int in 1 handle P (x, x) => x end", "<none>")
      val () = checkTy "wildcards may repeat" ("fn (_, _) => 1", "'a * 'b -> int")
      val () = checkTy "constructors may repeat" ("fn (NONE, NONE) => 1", "'a option * 'b option -> int")
      val () = checkProg "variable twice in curried arguments"
                 ("fun f x x = x", ["'a -> 'b -> 'a"], ["duplicate variable in pattern: x"])
      val () = checkProg "same variable in two clauses"
                 ("fun f 0 x = x | f _ x = x", ["int -> 'a -> 'a"], [])
      val () = checkProg "three times is one diagnostic"
                 ("fun f x x x = x", ["'a -> 'b -> 'c -> 'a"], ["duplicate variable in pattern: x"])
      val () = checkTy "label twice in a record" ("{a=1, a=true}", "<none>")
      val () = checkTy "label twice in a record pattern" ("fn {a=x, a=y} => x", "<none>")
      val () = checkTy "label twice in a record type" ("fn (x : {a:int, a:bool}) => x", "<none>")
      val () = checkTy "real literal in a pattern" ("fn 1.5 => 1 | _ => 2", "<none>")
      val () = checkTy "label 0" ("{0=1}", "<none>")
      val () = checkTy "label with a leading zero" ("{01=1}", "<none>")
      val () = checkTy "negative label" ("{~1=1}", "<none>")
      val () = checkTy "selector 0" ("#0", "<none>")
      val () = checkTy "label 0 in a pattern" ("fn {0=x} => x", "<none>")
      val () = checkTy "label 0 in a type" ("fn (x : {0:int}) => x", "<none>")
      val () = checkTy "label 10" ("#10", "{10:'a, ...} -> 'a")
      val () = checkProg "val ... and"
                 ("val x = 1 and x = true", ["int", "bool"], ["duplicate binding: x"])
      val () = checkProg "val rec ... and"
                 ("val rec f = fn 0 => 1 and f = fn 0 => 2", ["int -> int", "int -> int"],
                  ["duplicate binding: f"])
      val () = checkProg "fun ... and"
                 ("fun f 0 = 1 and f 0 = 2", ["int -> int", "int -> int"], ["duplicate binding: f"])
      val () = checkProg "fun and its argument may share a name" ("fun f f = f", ["'a -> 'a"], [])
      val () = checkProg "type ... and"
                 ("type t = int and t = bool", [], ["duplicate type: t"])
      val () = checkProg "datatype ... and"
                 ("datatype t = A and t = B", [], ["duplicate type: t"])
      val () = checkProg "datatype withtype"
                 ("datatype t = A withtype t = int", [], ["duplicate type: t"])
      val () = checkProg "constructor twice in one datatype"
                 ("datatype t = A | A", [], ["duplicate constructor: A"])
      val () = checkProg "constructor in two joined datatypes"
                 ("datatype t = A and u = A", [], ["duplicate constructor: A"])
      val () = checkProg "exception ... and"
                 ("exception E and E", [], ["duplicate exception: E"])
      val () = checkProg "type parameter twice"
                 ("type ('a, 'a) t = 'a", [], ["duplicate type variable: 'a"])
      val () = checkProg "separate declarations may reuse a name"
                 ("val x = 1 val x = true type t = int type t = bool", ["int", "bool"], [])

      val () = section "Printing nested record tails"
      fun nested t = Elab.tyToString
                       (Elab.TRecord ([("a", Elab.TVar 5)],
                                      SOME (Elab.TRecord ([("b", t)], NONE))))
      val () = checkString "a variable only in the tail" ("{a:'a, b:'b}", nested (Elab.TVar 7))
      val () = checkString "the same variable in the tail" ("{a:'a, b:'a}", nested (Elab.TVar 5))

      val () = section "Type-at-position in long spans"
      (* a line difference of 2200 used to overflow 32 bits *)
      val long = "val t = [\n" ^ String.concat (List.tabulate (2200, fn _ => "1,\n")) ^ "1]"
      val () = checkString "element of a list over 2200 lines"
                 ("int", typeAtStr (long, 1, 0) handle e => "raised " ^ exnName e)
      val () = checkString "the list itself"
                 ("int list", typeAtStr (long, 1, 1) handle e => "raised " ^ exnName e)
      val () = checkString "inner expression ending on the same line"
                 ("int", typeAtStr ("val t = (true,\n  7)", 1, 2))

      (* These used to run forever, so they come last. *)
      val () = section "Termination"
      val () = checkTy "open record joined with itself"
                 ("fn r => if #a r then r else r", "{a:bool, ...} -> {a:bool, ...}")
      val () = checkTy "open record compared with itself"
                 ("fn r => (#a r, r = r)", "{a:'a, ...} -> 'a * bool")
      val () = checkTy "open record listed twice"
                 ("fn r => (#a r; [r, r])", "{a:'a, ...} -> {a:'a, ...} list")
      val () = checkTy "two open records become one"
                 ("fn r => fn s => (#a r + 1; #b s ^ \"\"; [r, s])",
                  "{a:int, b:string, ...} -> {a:int, b:string, ...} -> {a:int, b:string, ...} list")
      val () = checkProg "synonym that mentions itself"
                 ("type t = t list val x : t = []",
                  ["t list"], ["unknown type constructor: t"])
      val () = checkProg "synonym of its own former meaning"
                 ("type t = int type t = t list val x : t = [1]", ["int list"], [])
    in
      Harness.run ()
    end

  val run = runAll
end
