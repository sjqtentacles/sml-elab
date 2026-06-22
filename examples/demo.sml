(* demo.sml - infer principal types for a handful of expressions, then
   elaborate a small program (a polymorphic tree datatype + a recursive
   function) and report each top-level binding's type, a type error with its
   source span, and a type-at-position query. Deterministic: identical output
   on every run and both compilers. *)

fun show NONE = "<none>"
  | show (SOME t) = Elab.tyToString t

fun line s = print (s ^ "\n")

val () = line "Principal types of expressions:"
val () =
  List.app
    (fn s => line ("  " ^ s ^ "  :  " ^ show (Elab.typeOf s)))
    [ "fn x => x"
    , "fn f => fn g => fn x => f (g x)"
    , "let val id = fn x => x in (id 1, id true) end"
    , "map"
    , "fn r => #x r + 1"
    , "1 :: 2 :: 3 :: nil" ]

val prog =
  "datatype 'a tree = Leaf | Node of 'a tree * 'a * 'a tree\n\
  \fun size t = case t of Leaf => 0 | Node (l, _, r) => size l + 1 + size r\n\
  \val answer = size (Node (Leaf, 7, Leaf))"

val () = line "\nElaborating a program:"
val () = line prog
val r = Elab.elaborate prog
val () = line "\nTop-level binding types:"
val () =
  List.app
    (fn (sp, t) => line ("  " ^ Pos.spanToString sp ^ "  :  " ^ Elab.tyToString t))
    (#types r)

val bad = "val oops = 1 + true"
val () = line ("\nA deliberately ill-typed program:  " ^ bad)
val () = line "Diagnostics (with spans):"
val () =
  case #diagnostics (Elab.elaborate bad) of
      [] => line "  (none)"
    | ds => List.app (fn (sp, m) => line ("  " ^ Pos.spanToString sp ^ "  " ^ m)) ds

val () = line "\nType-at-position in  val p = (true, 0)"
val () = line ("  at 0:9  (the `true`)  =  " ^ show (Elab.typeAt "val p = (true, 0)" (Pos.mkPos (0, 9))))
val () = line ("  at 0:15 (the `0`)     =  " ^ show (Elab.typeAt "val p = (true, 0)" (Pos.mkPos (0, 15))))
