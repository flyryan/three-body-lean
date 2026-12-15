module

public import ThreeBody.SpatialTuneFormula

/-! # A zero at a numbered pass is exactly a true binary collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Sweep
variable (H : Sweep p k)

lemma peri (n : ℕ) :
    Peri (H.heat (H.tick n)) (H.reading n) (lengthAt H.f (H.date n)) := by
  have hh := H.tick_nonneg n
  refine ⟨H.energy hh,H.spin_band hh,⟨(H.size hh).1,H.close n⟩,?_⟩
  have hr := H.trial.areas (H.ray.nonneg hh)
  rw [show pairing H.f (H.α (H.tick n)) = 0 from H.v_zero n,zero_pow (by decide),add_zero] at hr
  exact hr

lemma impact (n : ℕ) :
    lengthAt H.f (H.date n) = 0 ↔ H.reading n = 0 := (H.peri n).contact

theorem when (ht : 0 < t) :
    lengthAt H.f t = 0 ↔ ∃ n, t = H.date n ∧ H.reading n = 0 := by
  constructor
  · intro hz
    obtain ⟨n,rfl⟩ := H.occurrence ht hz
    exact ⟨n,rfl,(H.impact n).mp hz⟩
  rintro ⟨n,rfl,hn⟩
  exact (H.impact n).mpr hn

lemma limit : Tendsto H.reading atTop (𝓝 (target p k)) :=
  H.trial.signed_limit.comp H.increasing_time

lemma close_target (n : ℕ) : |target p k - H.reading n| ≤ 1/50000 :=
  H.trial.tide (H.date_pos n).le

lemma late_bound (n : ℕ) : |target p k - H.reading n| ≤
    5/(498+9/40*((n:ℝ)+1))^2 := by
  have h := H.date_pos n
  have hx := H.trial.uncertainty h.le
  have hu : 498+9/40*((n:ℝ)+1) ≤ clearance mass 2 H.f (H.date n) := by
    have hg := H.trial.tail.grows _ h.le
    rw [Tilt.initial_radius H.trial.run] at hg
    unfold clearance
    linarith only [hg,(H.date_range n).1,
      mul_le_mul_of_nonneg_right (Tilt.pace_min H.trial.fast) h.le]
  apply hx.trans
  rw [div_le_div_iff₀ (mul_pos H.trial.tail.pace
    (sq_pos_of_pos (H.trial.tail.positive h.le))) (by positivity)]
  have hv := pow_le_pow_left₀ (by positivity) hu 2
  linarith only [hv,mul_le_mul_of_nonneg_right (Tilt.pace_min H.trial.fast)
    (sq_nonneg (clearance mass 2 H.f (H.date n))),sq_nonneg (clearance mass 2 H.f (H.date n))]

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
