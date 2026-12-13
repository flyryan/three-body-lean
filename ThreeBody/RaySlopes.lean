module

public import ThreeBody.RayGravity

/-! # Monotonicity of the collinear shape force -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

lemma W_deriv (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (W M) (dW M x) x := by
  have ha := hx.1
  have hb := sub_pos.mpr hx.2
  have hl := hasDerivAt_id' x
  have hr := hl.const_sub 1
  have ht := (((hr.const_mul M.m₂).const_add M.m₁).neg.div (hl.pow 2) (sq_pos_of_pos ha).ne').add
    (((hl.const_mul M.m₂).const_add M.m₃).div (hr.pow 2) (sq_pos_of_pos hb).ne')
  convert! ((ht.add (hl.const_mul M.m₁)).sub (hr.const_mul M.m₃)).const_mul M.G using 1
  simp only [Pi.pow_apply,Pi.neg_apply]
  unfold dW B load g
  field_simp
  ring

lemma B_deriv (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (B M) (dB M x) x := by
  have ha := hx.1
  have hb := sub_pos.mpr hx.2
  have hl := hasDerivAt_id' x
  have hr := hl.const_sub 1
  have f := (((hasDerivAt_const x (M.m₁+M.m₂)).div (hl.pow 3) (pow_pos ha 3).ne').add
    ((hasDerivAt_const x (M.m₂+M.m₃)).div (hr.pow 3) (pow_pos hb 3).ne'))
  have g₁ := ((hasDerivAt_const x M.m₂).div (hl.pow 2) (sq_pos_of_pos ha).ne').const_add (M.m₁+M.m₃)
  have g₂ := g₁.add ((hasDerivAt_const x M.m₂).div (hr.pow 2) (sq_pos_of_pos hb).ne')
  convert! (((f.add_const M.m₁).add_const M.m₃).const_mul M.G).sub
    ((g₂.const_mul M.G).const_mul 2) using 1
  simp only [Pi.pow_apply]
  unfold dB
  field_simp
  ring

lemma W_increasing (M : Masses) : StrictMonoOn (W M) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx =>
    (W_deriv M hx).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro x hx
  rw [(W_deriv M hx).deriv]
  exact dW_pos M hx

end ThreeBody.Release.Cut
