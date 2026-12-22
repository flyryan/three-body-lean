import RayTrialFinal

/-! The velocity cross product vanishes for every accepted nearby launch in the hull. -/
namespace Three.RayRows
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RaySeed
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ} {l : V ℝ}

lemma lock (th : Thin m r E ℓ n) (w : Ordered v e x y)
    (irr : Irregular m x y) (l : V ℝ) :
    RayTrial.property m r n v (RayAngle.read v l e) := by
  filter_upwards [RayRegion.near w irr] with z h
  intro g d b H sc p k
  rw [RayAngle.zero (RayBarrier.straight th sc p k h),RayAngle.zero (RayAngle.collinear w)]

def active (l : V ℝ) (b : Point) :=
  RayFrame.pos l b .x ≠ 0 ∨ RayFrame.pos l b .y ≠ 0

def escapes (e : V ℝ) (b : Point) := ∃ l : V ℝ, l ⋆₃ e=0 ∧ active l b

end
end Three.RayRows
