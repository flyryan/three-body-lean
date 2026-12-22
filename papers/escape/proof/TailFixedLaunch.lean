import TailFixedPropagate

/-! Pass between the physical time and the outgoing clock, in both directions. -/
namespace Three.TailFixed
noncomputable section
open RealPhase Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair ExitPlane TailAction
variable {m : Data} {T : Point →ₗ[ℝ] Point} {v q b : Point} {g s t d : ℝ} {H : Track}
  {I : Set ℝ} {z y : ℝ → State}


lemma clock_change (k : Scales m g d 1) (t : ℝ) :
    TailFlight.factor 1 d 1 * (d*t)=t := by
  have w := k.distance.ne'
  rw [TailFlight.factor]
  field_simp

lemma inside (k : Scales m g d 1) (i : -3<t) : d*t ∈ times 1 d 1 := by
  change -3<TailFlight.factor 1 d 1 * (d*t)
  rwa [clock_change k]

lemma scaled (k : Scales m g d 1) :
    keeps T (run m g v b H 1 d 1 (d*t)) ↔
      T (pos m g v b H t) = pos m g v b H t ∧
      T (TailFlight.vel m g v H t) = TailFlight.vel m g v H t := by
  simp only [keeps,run,clock_change k,one_mul,one_smul,map_smul]
  exact and_congr ((smul_right_injective Point k.distance.ne').eq_iff) Iff.rfl

theorem at_time (a : TailAction.Good m T) (k : Scales m g d 1) (p : Sol m g v b H)
    (u : T v=v) (w : T b=b) (i : -3<t) :
    T (pos m g v b H t)=pos m g v b H t ∧
    T (TailFlight.vel m g v H t)=TailFlight.vel m g v H t := by
  obtain ⟨s,e,j⟩ := ((TailAction.fixed a p u w).and (eventually_gt_atTop (-3:ℝ))).exists
  exact (scaled k).mp (propagate a (ordinary p k (one_pow 2)) (inside k j) (inside k i)
    ((scaled k).mpr e))

end
end Three.TailFixed
