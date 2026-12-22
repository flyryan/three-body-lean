import RayRegionLengths

/-! The excluded central ratio remains excluded in a neighborhood of a fixed ordered diagram. -/
namespace Three.RayRegion
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RealPhase.Data.Restriction
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {i : Edge}

lemma change (v : Point) (h : 0<first v) (k : 0<second v) (m : Data) (i : Edge) :
    ContinuousAt (fun z=> RayCenter.rate m (first z) (second z) i) v := by
  have r (j : Edge) : ContinuousAt
      (fun z=> RayFrame.gaps (first z) (second z) j) v :=
    match j with
    | .x => (continuous .x).continuousAt
    | .y => (continuous .y).continuousAt
    | .z => ((continuous .x).add (continuous .y)).continuousAt
  have f (j : Edge) : RayFrame.gaps (first v) (second v) j ≠ 0 := by
    cases j
    · exact h.ne'
    · exact k.ne'
    · exact (add_pos h k).ne'
  have e (j : Edge) := (continuousAt_const (y:=-RayFrame.entries m i j)).div
    ((r j).pow 2) (pow_ne_zero 2 (f j))
  exact (((e .x).add (e .y)).add (e .z)).div (r i) (f i)

structure Area (m : Data) (v : Point) : Prop where
  acute : 0 < edgeAt v .x ⋆₃ edgeAt v .y
  unequalX : speed v .x ≠ speed v .z
  unequalY : speed v .y ≠ speed v .z
  separate : m.m₁ = m.m₃ → speed v .x ≠ speed v .y
  irregular : Irregular m (first v) (second v)

end
end Three.RayRegion
