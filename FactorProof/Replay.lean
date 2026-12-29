import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Init },{ module := `Std }] {}
  let mut env := base
  for m in args do
    let (mod, _) ← readModuleData (← findOLean m.toName)
    let mut infos := {}
    for ci in mod.constants do
      infos := Std.HashMap.insert infos ci.name ci
    env ← env.replay infos
    IO.println s!"Replayed {m} ({mod.constants.size} declarations read)"
  if args.contains "Results" then
    for n in [`Factor.lower27, `Factor.lower26, `Factor.optimum27, `Factor.optimum26] do
      unless env.contains n do throw <| IO.userError s!"Missing {n}"
    IO.println "All four results found in replayed environment."
