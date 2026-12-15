module

public import ThreeBody.SpaceFlyoutRadialTurnTest

/-! # Every late reversal is a strict minimum or a strict maximum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
def Low (r : ℝ → ℝ) (t : ℝ) := ∀ᶠ u in 𝓝[≠] t, r t < r u
def High (r : ℝ → ℝ) (t : ℝ) := ∀ᶠ u in 𝓝[≠] t, r u < r t

lemma Low.minimum {r : ℝ → ℝ} (h : Low r t) : IsLocalMin r t := by
  filter_upwards [eventually_nhdsWithin_iff.mp h] with u hu
  rcases eq_or_ne u t with he|he
  · rw [he]
  exact (hu he).le

lemma High.maximum {r : ℝ → ℝ} (h : High r t) : IsLocalMax r t := by
  filter_upwards [eventually_nhdsWithin_iff.mp h] with u hu
  rcases eq_or_ne u t with he|he
  · rw [he]
  exact (hu he).le

lemma Low.no_maximum {r : ℝ → ℝ} (h : Low r t) (hm : IsLocalMax r t) : False := by
  obtain ⟨u,hu,hv⟩ := (h.and (mem_nhdsWithin_of_mem_nhds hm)).exists
  exact hu.not_ge hv

lemma High.no_minimum {r : ℝ → ℝ} (h : High r t) (hm : IsLocalMin r t) : False := by
  obtain ⟨u,hu,hv⟩ := (h.and (mem_nhdsWithin_of_mem_nhds hm)).exists
  exact hu.not_ge hv

lemma classify_extrema {r p : ℝ → ℝ} (hr : ∀ s, 0 ≤ r s)
    (h : HasDerivAt p d t) (hd : 0 < d)
    (he : ∀ᶠ s in 𝓝 t, ∃ k : ℝ, 0 < k ∧ HasDerivAt (fun u => r u ^2/2) (k*sin (p s)) s) :
    (IsLocalMin r t ↔ cos (p t) = 1) ∧ (IsLocalMax r t ↔ cos (p t) = -1) ∧
      (cos (p t) = 1 → Low r t) ∧ (cos (p t) = -1 → High r t) := by
  let F := fun u => r u ^2/2
  have h0 (hs : IsLocalExtr r t) : cos (p t) = 1 ∨ cos (p t) = -1 := by
    have he' : IsLocalExtr F t := by
      rcases hs with hm|hm
      · left
        filter_upwards [hm] with s hs
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hr _) hs 2) two_pos.le
      right
      filter_upwards [hm] with s hs
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hr _) hs 2) two_pos.le
    obtain ⟨k,hk,hk'⟩ := he.self_of_nhds
    have hz := (mul_eq_zero.mp (hk'.deriv.symm.trans he'.deriv_eq_zero)).resolve_left hk.ne'
    have ho := sin_sq_add_cos_sq (p t)
    rw [hz] at ho
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (by linarith only [ho])
  have hh (hc : cos (p t) = 1 ∨ cos (p t) = -1) :
      ∀ᶠ s in 𝓝[≠] t, 0 < cos (p t)*d*(F s - F t) := by
    have hz : sin (p t) = 0 := by
      rcases hc with hc|hc <;> nlinarith only [sin_sq_add_cos_sq (p t),hc]
    have hn : cos (p t) ≠ 0 := by rcases hc with hc|hc <;> rw [hc] <;> norm_num
    exact turn_test h.sin hz (mul_ne_zero hn hd.ne') he
  have ha (hc : cos (p t) = 1) : Low r t := by
    filter_upwards [hh (Or.inl hc)] with s hs
    rw [hc,one_mul] at hs
    have hi := sub_pos.mp ((mul_pos_iff_of_pos_left hd).mp hs)
    exact lt_of_not_ge (fun hn => hi.not_ge
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hr _) hn 2) two_pos.le))
  have hb (hc : cos (p t) = -1) : High r t := by
    filter_upwards [hh (Or.inr hc)] with s hs
    rw [hc,neg_one_mul,neg_mul,←mul_neg,neg_sub] at hs
    have hi := sub_pos.mp ((mul_pos_iff_of_pos_left hd).mp hs)
    exact lt_of_not_ge (fun hn => hi.not_ge
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hr _) hn 2) two_pos.le))
  exact ⟨⟨fun hm => (h0 (.inl hm)).resolve_right fun hc => (hb hc).no_minimum hm,
      fun hc => (ha hc).minimum⟩,
    ⟨fun hm => (h0 (.inr hm)).resolve_left fun hc => (ha hc).no_maximum hm,
      fun hc => (hb hc).maximum⟩,ha,hb⟩

end RadialPhase
end Tidal

end ThreeBody.Space
