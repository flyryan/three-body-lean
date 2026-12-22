import LineOrderedWeights

/-! Project the physical acceleration on each adjacent gap. -/
namespace Three.LineOrdered
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex LineOrder ComplexConjugate
variable {E : Type} [Field E] {ι : ℝ →+* E} {g : Mix E} {f : Mix ℝ} {σ : Edge → ℝ}
  {i j k : I} {m : Data} {a w : ℂ} {p q r : ℝ}
  {M h : ℝ} {x y u v : E} {D : E → E}


theorem projection (d : LineReal.System ι x y u v D h a w p q r) (z : ℂ) :
    D (gap ι u v z) =
    -(ι (dot z a*p)/gap ι x y a^2) - ι (dot z w*q)/gap ι x y w^2 -
        ι (dot z (a+w)*r)/(gap ι x y a+gap ι x y w)^2 := by
  rw [gap_deriv d.law d.fixed,d.udot,d.vdot]
  unfold ax ay
  rw [gap_sum]
  simp only [dot,gap,map_mul,map_add]
  ring

theorem wedge (i : LineNormals.independent a w) (ι : ℝ →+* E)
    (b : x*v-y*u≠0) :
    gap ι x y a * gap ι u v w - gap ι x y w * gap ι u v a ≠ 0 := by
  have n : a.re*w.im-a.im*w.re≠0 := by
    intro e
    apply i
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im]
    · ring
    linear_combination -2*e
  have h : ι (a.re*w.im-a.im*w.re)≠0 := (map_ne_zero_iff ι ι.injective).2 n
  have r := mul_ne_zero h b
  rw [show gap ι x y a * gap ι u v w - gap ι x y w * gap ι u v a =
    ι (a.re*w.im-a.im*w.re)*(x*v-y*u) by simp only [gap,map_mul,map_sub];ring]
  exact r

end
end Three.LineOrdered
