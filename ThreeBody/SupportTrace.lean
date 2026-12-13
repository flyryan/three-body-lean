module

public import ThreeBody.EdgeSupport

/-! # The comparison form determines the velocities even at rank one -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E} {R B : ℝ → Form}

namespace Support
variable (H : Support D T P R)
include H

theorem shorten (hs : 0 < S) (he : S ≤ T) : Support D S P R := by
  have hi : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right he
  have hu (u) (ht : u ∈ Ico 0 S) : u ∈ Ico 0 T := ⟨ht.1,ht.2.trans_le he⟩
  refine ⟨hs,fun _ ht => H.flow _ (hi ht),fun _ ht => H.regular _ (hi ht),
    fun _ ht => H.jet _ (hu _ ht),fun _ ht => H.radial_form _ (hu _ ht),
    fun _ ht => H.nonpos _ (hu _ ht),?_⟩
  intro u ht x y
  apply le_trans _ (H.lower _ (hu _ ht) x y)
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sub_pos.mpr ht.2) (sub_le_sub_right he _)

theorem represents (ht : t ∈ Ioo 0 T) :
    (R t).X (P.x t) (P.y t) = P.v t ∧ (R t).Y (P.x t) (P.y t) = P.w t := by
  have hh := Ioo_subset_Icc_self ht
  have hu := H.flow t hh
  have hd := (H.jet _ (Ioo_subset_Ico_self ht)).pair hu.dx hu.dy
  have he := (H.radial_deriv hh).congr_of_eventuallyEq
    (show (fun u => (R u).Q (P.x u) (P.y u)) =ᶠ[𝓝 t] P.radial from by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hup
      exact H.radial_form _ (Ioo_subset_Ico_self hup))
  have hw := hd.unique he
  rw [Form.flow_eval,D.force_self (H.regular _ hh)] at hw
  let X := (R t).X (P.x t) (P.y t)
  let Y := (R t).Y (P.x t) (P.y t)
  have hz : ‖X-P.v t‖^2 + ‖Y-P.w t‖^2 = 0 := by
    unfold X Y
    rw [norm_sub_sq_real,norm_sub_sq_real]
    unfold Path.energy2 at hw
    linarith only [hw]
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hz
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h₁)),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h₂))⟩

lemma determinant (ht : t ∈ Ioo 0 T) :
    (R t).det * (‖P.x t‖^2+‖P.y t‖^2) = (R t).tr * P.radial t - P.energy2 t := by
  have h := (R t).cayley (P.x t) (P.y t)
  rw [(H.represents ht).1,(H.represents ht).2,H.radial_form _ (Ioo_subset_Ico_self ht)] at h
  unfold Path.energy2
  linarith only [h]

theorem trace_anti (u : E) (hu : ‖u‖ = 1) :
    AntitoneOn (fun t => (R t).tr) (Ico 0 T) := by
  have h t (ht : t ∈ Ico 0 T) := (H.jet _ ht).trace
  apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
  · exact fun _ ht => (h _ ht).continuousAt.continuousWithinAt
  · rw [interior_Ico]
    exact fun _ ht => (h _ (Ioo_subset_Ico_self ht)).differentiableAt.differentiableWithinAt
  rw [interior_Ico]
  intro t ht
  rw [(h t (Ioo_subset_Ico_self ht)).deriv]
  have h₁ := D.force_nonneg (P.x t) (P.y t) u 0
  have h₂ := D.force_nonneg (P.x t) (P.y t) 0 u
  simp [Form.Q,hu] at h₁ h₂
  unfold Form.tr Form.det
  linarith only [h₁,h₂,sq_nonneg (R t).a,sq_nonneg (R t).b,sq_nonneg (R t).c]

end Support

end ThreeBody.Brake
