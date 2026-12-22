import OpenLockFinal

/-! The scaled measurement occurs on an ordinary continuation in the original units. -/
namespace Three.OpenPlanes
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal ExitNormal ExitFamily
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple} {x w : Point} {Q Z : ℝ → Point} {h : Params → Track} {δ : ℝ}


def clock (d s t : ℝ) := (d*t⁻¹)*(s-4)

theorem after (p : 0 < d) (e : 0 < t) :
    TailFlight.factor 1 (d*t⁻¹) 1 * clock d s t = s-4 := by
  unfold TailFlight.factor clock
  field_simp

theorem time (p : 0 < d) (e : 0 < t) (u : 1<s) :
    clock d s t ∈ times 1 (d*t⁻¹) 1 := by
  change -3 < TailFlight.factor 1 (d*t⁻¹) 1 * clock d s t
  rw [after p e]
  linarith

theorem read (p : 0 < d) (e : 0 < t) :
    run m (g*t) v (q+t • b) (family h g v b q t) 1 (d*t⁻¹) 1 (clock d s t) =
      ExitClock.scaled m g v b q h d s t := by
  rw [run,after p e,one_mul,one_smul,mul_smul]
  rfl

theorem safe (sc : Scales m g d 1) (e : 0<t)
    (f : Sol m (g*t) v (q+t • b) (family h g v b q t)) (u : 1<s) :
    Apart (ExitClock.scaled m g v b q h d s t).1 := by
  rw [←read sc.distance e]
  exact (TailFlight.ordinary f (OpenLock.units sc e) (one_pow 2)).ok _ (time sc.distance e u)

end
end Three.OpenPlanes
