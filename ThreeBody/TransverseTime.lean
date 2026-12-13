module

public import ThreeBody.ProjectForce

/-! # A lower bound on time from the equation transverse to the final line -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

lemma traversal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f j m : ℝ → X} (ht : 0 < T) (hk : 0 < k)
    (hq : ContinuousOn f (Icc 0 T)) (hj : j 0 = 0)
    (hx : 0 < ‖f 0 - f T‖)
    (hf : ∀ s ∈ Ico 0 T, HasDerivAt f (j s) s)
    (hv : ∀ s ∈ Ico 0 T, HasDerivAt j (m s) s)
    (hb : ∀ s ∈ Ico 0 T, ‖m s‖ ≤ k * ‖f s - f T‖) :
    2 ≤ k * T^2 := by
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
    ((hq.sub (continuousOn_const (c := f T))).norm)
  let b := ‖f a - f T‖
  have hp : 0 < b := hx.trans_le (hm (left_mem_Icc.mpr ht.le))
  have hspeed (s : ℝ) (hs : s ∈ Ico 0 T) : ‖j s‖ ≤ k*b*s := by
    have hsub : Icc 0 s ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt hs.2⟩
    have hw := norm_image_sub_le_of_norm_deriv_right_le_segment
      (f := j) (a := 0) (b := s) (C := k*b)
      (fun x h => (hv _ (hsub h)).continuousAt.continuousWithinAt)
      (fun x h => (hv x (hsub (Ico_subset_Icc_self h))).hasDerivWithinAt)
      (fun x h => (hb x (hsub (Ico_subset_Icc_self h))).trans
        (mul_le_mul_of_nonneg_left (hm (Ico_subset_Icc_self (hsub (Ico_subset_Icc_self h)))) hk.le))
      s (right_mem_Icc.mpr hs.1)
    rw [hj,sub_zero,sub_zero] at hw
    exact hw
  have hsub : Ico a T ⊆ Ico 0 T := fun _ h => ⟨ha.1.trans h.1,h.2⟩
  have hd (s : ℝ) : HasDerivAt (fun u => k*b/2*u^2) (k*b*s) s := by
    convert! ((hasDerivAt_id' s).pow 2).const_mul (k*b/2) using 1
    ring
  have he : ‖f T-f a‖ ≤ k*b/2*T^2 := by
    have hi : ‖f a-f a‖ ≤ k*b/2*a^2 := by rw [sub_self,norm_zero];positivity
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun u => f u-f a) (f' := j) (a := a) (b := T)
      ((hq.mono (Icc_subset_Icc_left ha.1)).sub continuousOn_const)
      (fun x h => ((hf x (hsub h)).sub_const (f a)).hasDerivWithinAt) hi
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x h => hspeed x (hsub h)) (right_mem_Icc.mpr ha.2)
  rw [norm_sub_rev] at he
  have hm' : b ≤ k*b/2*T^2 := he
  apply le_of_mul_le_mul_right _ hp
  linarith only [hm']

theorem Contact.transverse (H : Contact M T q v) (hl : lineup (q T))
    (hd : 0 < d) (hs : ∀ s ∈ Ico 0 T, SeparatedBy d (distances (q s))) :
    2 ≤ rateCap M d * T^2 := by
  obtain ⟨L,hx,hy,hp⟩ := project_in_triangle (H.rank 0 (left_mem_Ico.mpr H.time)) hl
  let C := projectAll L
  exact traversal (f := C ∘ q) (j := C ∘ v) (m := fun s => C (M.accel (q s)))
    H.time (rateCap_pos M hd) (C.continuous.comp_continuousOn H.continuous)
    (by simp [H.rest]) hp
    (fun s h => C.hasFDerivAt.comp_hasDerivAt s (H.speed s h))
    (fun s h => C.hasFDerivAt.comp_hasDerivAt s (H.newton s h))
    (fun s h => project_force M L hd (norm_nonneg _) hx hy le_rfl (hs s h))

end ThreeBody.Release
