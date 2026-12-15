module

public import ThreeBody.SpatialTuneReading

/-! # A common asymptotic gap for every late close pass -/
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

def innerGap (s : ℝ) := gap (instant mass H.trial.leg.e H.f s) (signed H.f s)

lemma lower (ht : 0 ≤ t) : H.innerGap t ≤ lengthAt H.f t := by
  let r := lengthAt H.f t
  let a := instant mass H.trial.leg.e H.f t
  let j := signed H.f t
  have hr : 0 ≤ r := norm_nonneg _
  have ha : a ≤ 0 := (H.trial.energy ht).2.trans (by norm_num)
  have he : j^2 ≤ 4*r+2*a*r^2 :=
    (le_add_of_nonneg_right (sq_nonneg (pairing H.f t))).trans_eq (H.trial.areas ht)
  have hs : (2+2*a*r)^2 ≤ 4+2*a*j^2 := by
    linarith only [mul_le_mul_of_nonpos_left he ha]
  have hv : 2+2*a*r ≤ √(4+2*a*j^2) := by
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).ge.trans (Real.sqrt_le_sqrt hs))
  change j^2/(2+√(4+2*a*j^2)) ≤ r
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [he,mul_le_mul_of_nonneg_right hv hr]

lemma upper (ht : 0 < t) (hm : IsLocalMin (lengthAt H.f) t) :
    lengthAt H.f t = H.innerGap t := by
  obtain ⟨n,rfl⟩ := (H.all_dates ht).mp hm
  exact (H.peri n).exact_gap

lemma limit_gap :
    ∃ h, Tendsto (instant mass H.trial.leg.e H.f) atTop (𝓝 h) ∧
      h ∈ Icc (-(21/10)) (-(19/10)) ∧
      Tendsto H.innerGap atTop (𝓝 (gap h (target p k))) := by
  obtain ⟨v,W,_,_,_,_,he⟩ := H.trial.leg.frequency
  have hh : Tendsto (instant mass H.trial.leg.e H.f) atTop (𝓝 (-(v^2)/2)) :=
    he.limit (by decide)
  have hi := (eventually_ge_atTop (0:ℝ)).mono fun t ht => H.trial.energy ht
  exact ⟨_,hh,isClosed_Icc.mem_of_tendsto hh hi,
    gap_cont.continuousAt.tendsto.comp (hh.prodMk_nhds H.trial.signed_limit)⟩

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
