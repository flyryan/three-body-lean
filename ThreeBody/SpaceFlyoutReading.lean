module

public import ThreeBody.SpaceFlyoutFour

/-! # A polynomial test on positions and the surviving velocity -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- W is the derivative of the outer Jacobi vector multiplied by
the pair mass. At a B–C contact this single velocity still exists. -/
def Test (M : Masses) (e : ℝ) (P : Triple3) (W : E) :=
  Four (M.m₂+M.m₃) (Detection.gravity M) (-e) (weight M)
    ⟪P.2.1 - P.1,P.2.1 - P.1⟫ ⟪P.2.2 - P.1,P.2.2 - P.1⟫
    ⟪Detection.observer M P,Detection.observer M P⟫ ⟪Detection.observer M P,W⟫

/-- Use this at any ordinary observation. -/
def Trial (M : Masses) (e : ℝ) (P Z : Triple3) := Test M e P (Detection.observer M Z)

lemma radial_dot (M : Masses) (P : Triple3) (w : E) :
    ⟪Detection.observer M P,(M.m₂+M.m₃) • w⟫ =
      (M.m₂+M.m₃)^2 * Early.outward (Flyout.offset M P) w * outerRadius M P := by
  rw [Detection.observer_eq,real_inner_smul_left,real_inner_smul_right,
    Early.outward,outerRadius]
  rcases eq_or_ne (Flyout.offset M P) 0 with hh|hh
  · simp [hh]
  have hp := (norm_pos_iff.mpr hh).ne'
  field_simp

lemma test_iff (he : e < 0) (M : Masses) (P : Triple3) (w : E) :
    Test M e P ((M.m₂+M.m₃) • w) ↔
    scale M e < separation P ∧ 0 < outerRadius M P - 2*scale M e ∧
    0 < Early.outward (Flyout.offset M P) w ∧
    2*Detection.gravity M/(outerRadius M P-2*scale M e) <
      Early.outward (Flyout.offset M P) w ^ 2 := by
  rw [Test,Detection.outer_square,radial_dot,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  exact four_iff (add_pos M.h₂ M.h₃) (Detection.positive_gravity M)
    (neg_pos.mpr he) (weight_pos M) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

lemma test_signal (he : e < 0) (H : Physical M e f t) :
    Test M e (f t) ((M.m₂+M.m₃) • deriv (jacobi M f) t) ↔
      Signal M (scale M e) f t := by
  rw [test_iff he]
  have h := short_of_negative M he
  have key (hs : scale M e < separation (f t)) :
      distance M (scale M e) f t = outerRadius M (f t) - 2*scale M e :=
    gap_eq M (h.small H hs)
  constructor
  · rintro ⟨hd,hr,hq,hi⟩
    rw [←key hd] at hr hi
    exact ⟨hr,hq,hi⟩
  intro i
  have hd : scale M e < separation (f t) :=
    (lt_add_of_pos_left _ (Pass.far i)).trans_le (gap_sep M (scale M e) (f t))
  rw [←key hd]
  obtain ⟨hi,hj,hk⟩ := i
  exact ⟨hd,hi,hj,hk⟩

theorem trial_signal (he : e < 0) (H : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    Trial M e (f t) (deriv f t) ↔ Signal M (scale M e) f t := by
  have hh : deriv (jacobi M f) t = Flyout.offset M (deriv f t) :=
    (Flyout.offset_deriv M (H.regular ho).2.1.hasDerivAt).deriv
  rw [←test_signal he H,hh,Trial,Detection.observer_eq]

theorem trial_iff (H : Journey M e D f) (he : e < 0) :
    Ejected D f ↔ ∃ t ∈ D, Sundman.ordinary (f t) ∧ Trial M e (f t) (deriv f t) := by
  constructor
  · intro i
    obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventual_iff H (short_of_negative M he)).mp i)
    have ho := (H.laws _ (hT T le_rfl).1).isolated
    have hsub : Ioi T ⊆ ({T} : Set ℝ)ᶜ := fun _ ht => ne_of_gt ht
    obtain ⟨t,ht,ht'⟩ := (eventually_mem_nhdsWithin.and
      (ho.filter_mono (nhdsWithin_mono T hsub))).exists
    obtain ⟨hd,hi⟩ := hT t (le_of_lt ht)
    exact ⟨t,hd,ht',(trial_signal he (H.laws t hd) ht').mpr hi⟩
  rintro ⟨t,ht,ho,hi⟩
  exact ((trial_signal he (H.laws t ht) ho).mp hi).escape H
    (short_of_negative M he) ht

end Ejection
end Tidal

end ThreeBody.Space
