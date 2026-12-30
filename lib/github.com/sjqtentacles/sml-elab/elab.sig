(* elab.sig

   A pure type elaborator / inferencer for a Core-subset of Standard ML, over
   the position-carrying `sml-mlast` AST (v2). The elaborator implements
   Hindley-Milner type inference (Algorithm W) extended to the real SML type
   universe: function types, tuples, records (with row variables for `#lab`
   selectors and flexible patterns), lists, `option`, and user-declared
   `type`/`datatype`/`exception` constructors, over the base types
   int/word/real/char/string/bool/unit/exn.

   Inference is principal and let-polymorphic: types are generalised at `let`
   and at top-level `val`/`fun` bindings, with full occurs-checked unification.
   `tyToString` renders a type with type variables renamed canonically
   (`'a`, `'b`, ... in order of first appearance), so principal types are
   reproducible and BYTE-IDENTICAL across MLton and Poly/ML.

   A type variable in an annotation stands for any type: it is scoped to the
   outermost val/fun declaration that mentions it outside a nested one (or to
   the whole expression, for `typeOf`), and using it at one type is an error.

   Errors (unbound identifier, type mismatch, occurs-check failure, arity
   mismatch, parse/lex errors) are RETURNED as diagnostics carrying source
   spans, never raised; elaboration recovers and continues so a single program
   yields all of its diagnostics.

   No FFI, threads, clock or randomness: same input -> same output. *)

signature ELAB =
sig
  type pos  = Pos.pos     (* { line : int, col : int }, 0-based *)
  type span = Pos.span    (* { lo : pos, hi : pos }, end-exclusive *)

  (* The type universe. Tuples (`TTuple`, arity >= 2) are kept distinct from
     records for readable printing; `unit` is `TCon ("unit", [])`. A record
     `TRecord (fields, tail)` has its `fields` sorted by label -- all-digit
     labels ordered numerically (by arbitrary-precision value, so oversized
     labels never overflow) and ahead of alphabetic labels; `tail = NONE`
     is a closed record, while `tail = SOME (TVar r)` is an open/extensible
     record whose remaining fields are the row variable `r` (this is what makes
     `#lab` selectors and flexible record patterns principal). Type constructor
     applications - base types, `list`, `option`, and user datatypes/synonyms -
     are `TCon (name, args)`. *)
  datatype ty =
      TVar    of int
    | TCon    of string * ty list
    | TArrow  of ty * ty
    | TTuple  of ty list
    | TRecord of (string * ty) list * ty option

  (* Render a type with canonical appearance-order variable names. *)
  val tyToString : ty -> string

  (* Principal type of a single expression string. NONE if it fails to parse,
     references an unbound identifier, or is ill-typed. *)
  val typeOf : string -> ty option

  (* Elaborate a whole program. `types` pairs the source span of each
     top-level value/function binding with its principal (generalised) type,
     in source order. `diagnostics` lists every error with its span. *)
  type result = { types : (span * ty) list, diagnostics : (span * string) list }
  val elaborate : string -> result

  (* The principal type of the innermost expression node whose span contains
     the given position (NONE if none / on error). *)
  val typeAt : string -> pos -> ty option
end
