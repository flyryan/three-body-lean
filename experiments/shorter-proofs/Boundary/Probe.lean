import ThreeBody.Join
import Lean.Elab.Command
open Lean Elab Command
run_cmd do
  let e ← getEnv
  IO.println (e.header.moduleNames.filter (· == `Mathlib.Analysis.Calculus.FDeriv.Extend))
  IO.println e.header.moduleNames.size
#check continuous_if'
#check hasDerivWithinAt_Ici_of_tendsto_deriv
#check frontier_Iic
#check HasDerivWithinAt.norm_sq
#check HasDerivWithinAt.fst
#check HasDerivWithinAt.inner
#check HasDerivWithinAt.hasDerivAt
