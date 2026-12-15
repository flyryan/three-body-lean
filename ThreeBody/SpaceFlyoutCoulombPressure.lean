module

public import ThreeBody.SpaceFlyoutCoulombWeak

/-! # A positive internal virial drift in the two nonnegative regimes -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open RadialPhase (instant outside pairing)
open Flyout (innerMass outerMass inner_pos outer_pos left right left_pos right_pos)
open Detection (positive_gravity)
open Ejection (Ejected)
variable {h u : ℝ}

namespace Channel
variable (j : Channel M e D f)

lemma virial_pos (hh : 0 ≤ j.limit) :
    ∀ᶠ t in atTop, 0 < lengthAt f t →
      ∃ d, HasDerivAt (pairing f) d t ∧ gm M/2 ≤ lengthAt f t*d := by
  suffices hl : ∀ᶠ t in atTop, -(gm M/2) ≤ lengthAt f t * residual M e f t by
    filter_upwards [j.late,hl] with t ht hv hr
    refine ⟨_,j.virial ht hr,?_⟩
    have h₃ : lengthAt f t*(gm M/lengthAt f t) = gm M := mul_div_cancel₀ _ hr.ne'
    unfold residual at hv
    linarith only [hv,h₃]
  rcases hh.eq_or_lt with h|h
  · exact ((j.vanishes h.symm).eventually (lt_mem_nhds
      (neg_lt_zero.mpr (div_pos (gm_pos M) two_pos)))).mono fun _ ht => ht.le
  filter_upwards [j.remains.eventually (lt_mem_nhds (mul_pos two_pos h))] with t ht
  exact (neg_nonpos.mpr (div_pos (gm_pos M) two_pos).le).trans (mul_nonneg (norm_nonneg _) ht.le)

lemma occupied (ht : j.T ≤ t) :
    ∃ s > t, 0 < lengthAt f s := by
  have ho := (j.law ht).isolated
  have hsub : Ioi t ⊆ ({t} : Set ℝ)ᶜ := fun _ ht => ne_of_gt ht
  obtain ⟨s,hs,hs'⟩ := (eventually_mem_nhdsWithin.and
    (ho.filter_mono (nhdsWithin_mono t hsub))).exists
  exact ⟨s,hs,norm_pos_iff.mpr ((ordinary_edges _).mp hs').2.1⟩

lemma decreases (hT : j.T < T) (hq : ∀ t ≥ T, pairing f t ≤ 0)
    (hs : T ≤ s) (ht : s ≤ t) : lengthAt f t ≤ lengthAt f s := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply neg_le_neg_iff.mp
  apply increase (p₀:=fun u => -(lengthAt f u ^ 2)) ht
  intro u hu
  have hx := hs.trans hu.1
  exact ⟨_,(j.squared (hT.trans_le hx)).neg,neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos two_pos.le (hq u hx))⟩

lemma sometimes (hh : 0 ≤ j.limit) : ∃ᶠ t in atTop, 0 < pairing f t := by
  by_contra hn
  have hz : ∀ᶠ t in atTop, pairing f t ≤ 0 :=
    (not_frequently.mp hn).mono fun _ h => le_of_not_gt h
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_gt_atTop j.T).and hz)
  have hq (t : ℝ) (ht : T ≤ t) := (hT t ht).2
  have hl (t : ℝ) (ht : T ≤ t) : 0 < lengthAt f t := by
    obtain ⟨s,hs,hr⟩ := j.occupied (hT t ht).1.le
    exact hr.trans_le (j.decreases (hT _ le_rfl).1 hq ht hs.le)
  have hp := hl T le_rfl
  have hh' : Tendsto (pairing f) atTop atTop := by
    apply Detection.grows (div_pos (div_pos (gm_pos M) two_pos) hp)
    filter_upwards [eventually_ge_atTop T,j.virial_pos hh] with t ht hr
    obtain ⟨d,hd,hk⟩ := hr (hl t ht)
    have hd' : 0 < d := pos_of_mul_pos_right ((div_pos (gm_pos M) two_pos).trans_le hk) (hl t ht).le
    refine ⟨d,hd,(div_le_iff₀ hp).mpr ?_⟩
    rw [mul_comm d]
    exact hk.trans (mul_le_mul_of_nonneg_right (j.decreases (hT _ le_rfl).1 hq le_rfl ht) hd'.le)
  obtain ⟨_,ha,hb⟩ := (hz.and (hh'.eventually (eventually_gt_atTop 0))).exists
  exact hb.not_ge ha

end Channel

end Tidal.LongRange

end ThreeBody.Space
