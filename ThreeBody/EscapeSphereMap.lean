module

public import ThreeBody.EscapeSimilarity

/-! # Explicit representatives for every point of the unit sphere -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {p : Space3}

lemma polar (hp : ‖p‖ = 1) (hx : 1 + p 0 = 0) : p = binaryPoint := by
  have hs := norm3 p
  rw [hp,one_pow,show p 0 = -1 by linarith only [hx]] at hs
  apply PiLp.ext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  change p 0 = -1 ∧ p 1 = 0 ∧ p 2 = 0
  refine ⟨by linarith only [hx],sq_eq_zero_iff.mp ?_,sq_eq_zero_iff.mp ?_⟩ <;>
    linarith only [hs,sq_nonneg (p 1),sq_nonneg (p 2)]

/-- Away from the binary point, these two Jacobi vectors lift the sphere.
All configurations, including collinear and binary ones, are allowed here. -/
theorem sphere_lift (hp : ‖p‖ = 1) : ∃ x y : ℂ, 0 < sizeSq x y ∧ shape x y = p := by
  by_cases hx : 1 + p 0 = 0
  · have h : 0 < sizeSq 0 1 := size_pos (.inr one_ne_zero)
    exact ⟨0,1,h,((binary_iff h).mpr rfl).trans (polar hp hx).symm⟩
  let x : ℂ := ⟨1+p 0,0⟩
  let y : ℂ := ⟨√3*p 1/2,√3*p 2/2⟩
  have hn : x ≠ 0 := fun he => hx (congrArg Complex.re he)
  have hs := norm3 p
  rw [hp,one_pow] at hs
  have hr : (√3)^2 = 3 := sq_sqrt (by norm_num)
  have h₁ : ‖x‖^2 = (1+p 0)^2 := by
    simp only [x,Complex.sq_norm,Complex.normSq_apply]
    ring
  have h₂ : 4*‖y‖^2 = 3*(1-(p 0)^2) := by
    simp only [y,Complex.sq_norm,Complex.normSq_apply]
    linear_combination -3 * hs + (p 1^2 + p 2^2) * hr
  have hd : sizeSq x y = 6 * (1+p 0) := by
    rw [sizeSq,h₁,h₂]
    ring
  refine ⟨x,y,size_pos (.inl hn),?_⟩
  apply PiLp.ext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  have hd' := (size_pos (x := x) (y := y) (.inl hn)).ne'
  constructor
  · change (3*‖x‖^2-4*‖y‖^2)/sizeSq x y = p 0
    rw [div_eq_iff hd',h₁,h₂,hd]
    ring
  constructor
  · change 4*√3*⟪x,y⟫/sizeSq x y = p 1
    rw [div_eq_iff hd',hd,complex_dot]
    change 4*√3*((1+p 0)*(√3*p 1/2) + 0*(√3*p 2/2)) = _
    linear_combination 2 * (1+p 0) * p 1 * hr
  · change 4*√3*cross x y/sizeSq x y = p 2
    rw [div_eq_iff hd',hd,cross]
    change 4*√3*((1+p 0)*(√3*p 2/2) - 0*(√3*p 1/2)) = _
    linear_combination 2 * (1+p 0) * p 2 * hr

theorem sphere_range :
    {p : Space3 | ∃ x y : ℂ, 0 < sizeSq x y ∧ shape x y = p} = Metric.sphere 0 1 := by
  ext p
  rw [Metric.mem_sphere,dist_zero_right]
  constructor
  · rintro ⟨x,y,h,rfl⟩
    exact shape_unit h
  · exact sphere_lift

end ThreeBody.Release.Escape
