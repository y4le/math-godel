import Recursion
import Tower
open Sexp

def showTrace (name : String) (V : Sexp) (xname : String) (x : Sexp) : IO Unit := do
  let steps := trace V x 5
  IO.println s!"D {name} on {xname}: asks {name} about ({xname}, {xname}, c) for c = 0, 1, 2, ..."
  for (c, r) in steps do
    IO.println s!"  c = {c} -> {match r with | some v => toString v | none => "out of fuel"}"
  match steps.getLast? with
  | some (_, some nil) => IO.println "  ... still searching"
  | some (_, some _) => IO.println "  halts with t"
  | some (_, none) => IO.println "  stopped (query ran out of fuel)"
  | none => pure ()

def main : IO Unit := do
  IO.println "== Incompleteness of demoV (Godel.lean, Demo.lean) =="
  IO.println s!"demoV on (loop0, loop0, 0):  {repr (eval 10 demoV ⟪loop0, loop0, num 0⟫)}"
  IO.println s!"D demoV on loop0, fuel 100:  {repr (eval 100 (D demoV) loop0)}"
  IO.println s!"The true sentence demoV cannot certify: (D demoV) on itself never halts, where D demoV =\n{D demoV}"
  for n in [10, 100, 1000, 10000, 100000] do
    IO.println s!"  fuel {n}: {repr (eval n (D demoV) (D demoV))}"
  IO.println "\n== Certificate search, step by step (Demo.lean: trace) =="
  showTrace "demoV" demoV "loop0" loop0
  showTrace "demoV" demoV "D demoV" (D demoV)
  IO.println "\n== Quine (Recursion.lean: quine_runs) =="
  IO.println s!"quine = {quine}"
  IO.println s!"eval 30 quine () == some quine:  {eval 30 quine nil == some quine}"
  IO.println "\n== Escape ladder (Tower.lean: tower_incompleteness) =="
  let d n := D (tower n)
  IO.println s!"V0 on (d0, d0, 0):  {repr (eval 50 (tower 0) ⟪d 0, d 0, num 0⟫)}"
  IO.println s!"V1 on (d0, d0, 0):  {repr (eval 50 (tower 1) ⟪d 0, d 0, num 0⟫)}"
  IO.println s!"V1 on (d1, d1, 0):  {repr (eval 50 (tower 1) ⟪d 1, d 1, num 0⟫)}"
  for n in [0, 1, 2, 3, 4] do
    IO.println s!"  size of d{n} = D (tower {n}):  {(d n).size} nodes"
