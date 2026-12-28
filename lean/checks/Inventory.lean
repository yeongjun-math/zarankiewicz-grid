module
import Lean
import Grid

open Lean

-- Identify the exposed Grid names independently of the frozen declaration list.
run_cmd
  let env ← getEnv
  for (nm, _) in env.constants do
    if let some i := env.getModuleIdxFor? nm then
      let m := env.header.moduleNames[i]!
      if (`Grid).isPrefixOf m && (`Grid).isPrefixOf nm then
        for ax in ← collectAxioms nm do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {nm}"
        IO.println s!"{m}\t{nm}"
