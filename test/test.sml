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
    in
      Harness.run ()
    end

  val run = runAll
end
