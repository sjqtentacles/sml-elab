# sml-elab

[![CI](https://github.com/sjqtentacles/sml-elab/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-elab/actions/workflows/ci.yml)

A pure **type elaborator / inferencer** for a Core subset of Standard ML,
working over the position-carrying [`sml-mlast`](https://github.com/sjqtentacles/sml-mlast)
AST. It implements Hindley–Milner type inference (Algorithm W) extended to the
real SML type universe — function types, tuples, records (with **row variables**
for `#lab` selectors and flexible patterns), lists, `option`, and user-declared
`type`/`datatype`/`exception` constructors over the base types
int/word/real/char/string/bool/unit/exn.

Inference produces **principal** types and is let-polymorphic: types are
generalised at `let` and at top-level `val`/`fun` bindings, with full
occurs-checked unification. Types render with canonical type-variable renaming
(`'a`, `'b`, … in order of first appearance), so output is reproducible and
**byte-identical** under **MLton** and **Poly/ML**.

No dependencies beyond the vendored `sml-mlast` frontend, no FFI, no threads,
no clock, no randomness: the same input always produces the same output.
Errors (unbound identifier, type mismatch, occurs-check, arity, parse/lex) are
**returned as diagnostics with source spans**, never raised, and elaboration
recovers so one program surfaces all of its errors.

Numeric record labels are ordered by their arbitrary-precision integer value
(via `IntInf`), so record-field sorting is total and overflow-proof even for
labels beyond the 32-bit `int` range — no unchecked conversion can crash or
diverge between MLton and Poly/ML.

## API

```sml
signature ELAB =
sig
  type pos  = Pos.pos     (* { line : int, col : int }, 0-based *)
  type span = Pos.span    (* { lo : pos, hi : pos }, end-exclusive *)

  datatype ty =
      TVar    of int
    | TCon    of string * ty list                  (* int, bool, 'a list, user types *)
    | TArrow  of ty * ty
    | TTuple  of ty list                           (* arity >= 2 *)
    | TRecord of (string * ty) list * ty option    (* tail SOME _ = open record *)

  val tyToString : ty -> string                    (* canonical 'a,'b,... names *)
  val typeOf     : string -> ty option             (* principal type of an expression *)

  type result = { types : (span * ty) list, diagnostics : (span * string) list }
  val elaborate : string -> result                 (* whole-program elaboration *)

  val typeAt : string -> pos -> ty option          (* innermost type at a position *)
end
```

`unit` is `TCon ("unit", [])`. A record `TRecord (fields, tail)` keeps `fields`
sorted by label; `tail = NONE` is closed, while `tail = SOME (TVar r)` is an
open/extensible record (the row variable that makes `#lab` principal).

## Example

```sml
val SOME _ = Elab.typeOf "fn x => x"                      (* 'a -> 'a *)
val "('a -> 'b) -> 'a list -> 'b list" =
      Elab.tyToString (valOf (Elab.typeOf "map"))
val "int * bool" =
      Elab.tyToString (valOf (Elab.typeOf
        "let val id = fn x => x in (id 1, id true) end"))  (* let-polymorphism *)
val "{x:int, ...} -> int" =
      Elab.tyToString (valOf (Elab.typeOf "fn r => #x r + 1"))

(* whole programs: principal types of top-level bindings, plus spanned errors *)
val { types, diagnostics } =
      Elab.elaborate "fun len xs = case xs of [] => 0 | _ :: t => 1 + len t"
(* types = [(span, 'a list -> int)] ; diagnostics = [] *)
```

Running [`examples/demo.sml`](examples/demo.sml) with `make example` prints:

```
Principal types of expressions:
  fn x => x  :  'a -> 'a
  fn f => fn g => fn x => f (g x)  :  ('a -> 'b) -> ('c -> 'a) -> 'c -> 'b
  let val id = fn x => x in (id 1, id true) end  :  int * bool
  map  :  ('a -> 'b) -> 'a list -> 'b list
  fn r => #x r + 1  :  {x:int, ...} -> int
  1 :: 2 :: 3 :: nil  :  int list

Elaborating a program:
datatype 'a tree = Leaf | Node of 'a tree * 'a * 'a tree
fun size t = case t of Leaf => 0 | Node (l, _, r) => size l + 1 + size r
val answer = size (Node (Leaf, 7, Leaf))

Top-level binding types:
  1:0-1:72  :  'a tree -> int
  2:4-2:10  :  int

A deliberately ill-typed program:  val oops = 1 + true
Diagnostics (with spans):
  0:11-0:19  type mismatch: int vs bool

Type-at-position in  val p = (true, 0)
  at 0:9  (the `true`)  =  bool
  at 0:15 (the `0`)     =  int
```

## Covered vs. deferred

**Covered.** Expressions: literals, variables, tuples, records, `#lab`
selectors, lists, `::`/`@`, function application and infix-resolved operators,
`fn` (multi-arm), `case`, `let`, `if`, `while`, `andalso`/`orelse`, `raise`,
`handle`, sequencing, and type annotations (`:`). Patterns: wildcards,
variables, literals, tuples, lists, records (closed and flexible `...`),
constructor and infix-constructor patterns, `as`, and typed patterns.
Declarations: `val`, `val rec`, `fun` (multiple clauses, mutual recursion,
return-type annotations), `datatype` (constructors enter scope), `type`
synonyms (expanded on use), `exception`, `local`. Let-polymorphism /
generalisation at `let` and top level; annotation type variables that stay
general (`fun f (x : 'a) = x + 1` is an error), scoped as in the Definition,
section 4.6; the syntactic restrictions on repeated variables, labels and
declared names, real literals in patterns and numeric labels; principal types;
diagnostics with spans; type-at-position.

**Simplifications (documented).** Overloaded numeric/comparison operators
default to `int` (as the basis does for unresolved literals). Equality is given
type `'a * 'a -> bool` (the eqtype restriction is not tracked, so `''a` prints
as `'a`). Tuples are kept distinct from numeric-label records, so `#1` selectors
apply to records, not tuples. The value restriction is not enforced (there are
no mutable/`ref` types in the universe, so generalisation stays sound).

**Deferred.** Modules (`structure`/`signature`/`functor` are parsed but not
elaborated), `open` (after it, repeated variables in patterns are not reported,
as they may be constructors), and real arithmetic in the elaborator itself (CI variant A).

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-elab
smlpkg sync
```

Reference `lib/github.com/sjqtentacles/sml-elab/elab.mlb` from your own `.mlb`
(MLton / MLKit), or feed `sources.mlb` to `tools/polybuild` (Poly/ML). The
`sml-mlast` frontend is vendored under `lib/github.com/sjqtentacles/sml-mlast/`
and pulled in first.

## Layout

```
sml.pkg                                       smlpkg manifest
Makefile                                      MLton + Poly/ML targets
.github/workflows/ci.yml                      CI: MLton + Poly/ML (variant A)
lib/github.com/sjqtentacles/
  sml-elab/
    elab.sig     ELAB signature (type universe + API)
    elab.sml     Algorithm W elaborator over the positioned AST
    sources.mlb  ordered source list (vendored mlast first)
    elab.mlb     public basis
  sml-mlast/     vendored byte-for-byte (positioned lexer/parser/AST)
examples/
  demo.sml       inference + program elaboration walkthrough
test/
  harness.sml    shared assertion harness
  test.sml       261 golden principal-type / diagnostic / position checks
  entry.sml / main.sml
tools/polybuild  Poly/ML build wrapper
```

## Tests

261 deterministic checks: golden principal-type vectors for identity/combinators,
literals, tuples/lists/options, records and `#lab` selectors (closed, open and
flexible, plus numeric-label ordering that stays overflow-proof past the 32-bit
range), let-polymorphism, operators, conditionals/`case`/`fn`/`raise`/
`handle`/`while`, type annotations and basis combinators; program-level
elaboration of `val`/`fun`/`val rec`/mutual recursion/`datatype`/`type`/
`exception`; diagnostics (type mismatch with exact span, unbound identifier and
constructor, occurs-check, unknown type constructor, arity, parse error); and
type-at-position queries. Run `make all-tests` to verify identical output under
both compilers.

## License

MIT. See [LICENSE](LICENSE).
