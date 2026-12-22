import TailFixedLaunch

/-! The limiting velocity inherits any symmetry of a launch. -/
namespace Three.TailFixed
noncomputable section
open RealPhase Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair ExitPlane TailAction
variable {m : Data} {T : Point →ₗ[ℝ] Point} {v q b : Point} {g s t d : ℝ} {H : Track}
  {I : Set ℝ} {z y : ℝ → State}


theorem velocity (a : TailAction.Good m T) (k : Scales m g d 1) (p : Sol m g v b H)
    (e : keeps T (entry m g v b H 1)) : T v=v := by
  have f : T (pos m g v b H 0) = pos m g v b H 0 ∧
      T (TailFlight.vel m g v H 0) = TailFlight.vel m g v H 0 := by
    simpa only [keeps,entry,one_smul] using e
  have i := (scaled (v:=v) (b:=b) (t:=0) (H:=H) (T:=T) k).mpr f
  have h := ordinary p k (one_pow 2)
  have l := TailFlight.speed m g v H
  apply tendsto_nhds_unique_of_eventuallyEq
    (T.continuous_of_finiteDimensional.continuousAt.tendsto.comp l) l
  filter_upwards [eventually_gt_atTop (-3:ℝ)] with t j
  have r := propagate a h (inside k (show (-3:ℝ)<0 by norm_num)) (inside k j) i
  exact ((scaled k).mp r).2

end
end Three.TailFixed
