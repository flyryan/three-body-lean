import ThreeBody.SpaceFlyoutTuneWarm

/-! # Evaluate certified launch estimates without any trajectory queries

The output is a rational midpoint for the required initial transverse
relative speed and its absolute error. First column p denotes a specified
outward velocity, e a specified total energy. Only 31 bits are requested.
-/
open ThreeBody.Space ThreeBody.Space.Enclosures ThreeBody.Space.Enclosures.Tune

def main : IO Unit := do
  for p in [(1:ℚ), 5/4, 2, 5, 10, 20, 31] do
    if hp : 1 ≤ p ∧ p ≤ 31 then
      let d := initialSpeed (known p) (by rw [Number.val_known]; exact_mod_cast hp.1) 31
      IO.println s!"p {p} {d} {Search.noise 31}"
  for e in [(-(2/3):ℚ), -(1/2), 0, 1, 2, 10, 319] do
    if -(2/3) ≤ e ∧ e ≤ 319 then
      let d := initialEnergy (known e) 31
      IO.println s!"e {e} {d} {Search.noise 31}"
