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
  if args.contains "Square27" then
    for n in [`Ruler.lift,`Ruler.upgrade,`Ruler.footprint,`Ruler.dense,`Ruler.nominal,`Ruler.short_forced,`Ruler.short_minimum,`Ruler.short_nominal,
              `Ruler.plane,`Ruler.plane_survives,`Ruler.corner_bound,`Ruler.panel_exact,
              `Ruler.Square27.planar218,`Ruler.Square27.radius_limit,`Ruler.Square26.planar211,`Ruler.Square26.radius_limit,`Ruler.cartesian_min,
              `Factor.optimum26,`Factor.optimum27] do
      unless env.contains n do throw <| IO.userError s!"Missing {n}"
    IO.println "All nineteen results found in replayed environment."
