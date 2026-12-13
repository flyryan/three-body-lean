module

public import ThreeBody.GrowingOrder

/-! # A strict increase test for distances along the example -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Growing
open Scalene (Plane xy)

lemma dot_stays_positive {x u a b : E} (ht : t ∈ Icc (0:ℝ) 1) (hx : ‖x‖ ≤ 51)
    (hu : ‖u‖ ≤ 102) (hd : 416 ≤ ⟪x,u⟫)
    (ha : ‖a-(x+t • u)‖ ≤ 1) (hb : ‖b-u‖ ≤ 1) : 0 < ⟪b,a⟫ := by
  have h₁ : ‖x+t • u‖ ≤ 153 := by
    have hh := norm_add_le x (t • u)
    rw [norm_smul,Real.norm_of_nonneg ht.1] at hh
    linarith only [hx,hh,(mul_le_of_le_one_left (norm_nonneg u) ht.2).trans hu]
  have h₂ : ‖b‖ ≤ 103 := by linarith only [hb,hu,norm_le_norm_sub_add b u]
  have hh := (abs_le.mp ((abs_real_inner_le_norm b (a-(x+t • u))).trans
    (mul_le_mul h₂ ha (norm_nonneg _) (by norm_num)))).1
  have hg := (abs_le.mp ((abs_real_inner_le_norm (b-u) (x+t • u)).trans
    (mul_le_mul hb h₁ (norm_nonneg _) (by norm_num)))).1
  rw [inner_sub_right] at hh
  rw [inner_sub_left,inner_add_right u,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm x u] at hg
  linarith only [hh,hg,hd,mul_nonneg ht.1 (sq_nonneg ‖u‖)]

lemma increasing {f w : ℝ → E} {x u : E} (ht : T ≤ 1)
    (hc : ContinuousOn f (Icc 0 T)) (hf : ∀ s ∈ Ioo 0 T, HasDerivAt f (w s) s)
    (hx : ‖x‖ ≤ 51) (hu : ‖u‖ ≤ 102) (hd : 416 ≤ ⟪x,u⟫)
    (ha : ∀ s ∈ Ioo 0 T, ‖f s-(x+s • u)‖ ≤ 1 ∧ ‖w s-u‖ ≤ 1) :
    StrictMonoOn (fun s => ‖f s‖^2) (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.norm.pow 2)
  rw [interior_Icc]
  intro s hs
  have hh := dot_stays_positive ⟨hs.1.le,hs.2.le.trans ht⟩ hx hu hd (ha s hs).1 (ha s hs).2
  change 0 < deriv (fun x => ‖f x‖^2) s
  rw [(hf s hs).norm_sq.deriv]
  linarith only [hh,real_inner_comm (f s) (w s)]

theorem velocity {p w : ℝ → Bodies Plane} (H : Alignment system T p w)
    (hp : p 0 = startQ) (hw : w 0 = startV) (ht : T < 1) (hs : t ∈ Ico 0 T) :
    ‖w t - startV‖ ≤ 1/100 := by
  have hc := close H hp hw ht
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt hs.2⟩
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := w) (a := 0) (b := t)
    (fun _ hu => (H.newton _ (hsub hu)).continuousAt.continuousWithinAt)
    (fun _ hu => (H.newton _ (hsub (Ico_subset_Icc_self hu))).hasDerivWithinAt)
    (fun u hu => little_pull hu.1 (hc u (Ico_subset_Icc_self (hsub (Ico_subset_Icc_self hu)))))
    t (right_mem_Icc.mpr hs.1)
  rw [hw] at h
  linarith only [h,hs.2,ht]

end Growing

end ThreeBody.Release
