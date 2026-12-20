import LineOrderedMetric

/-! In the adjacent-gap basis the couplings reduce to three positive masses times G. -/
namespace Three.LineOrdered
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex LineOrder ComplexConjugate
variable {E : Type} [Field E] {ι : ℝ →+* E} {g : Mix E} {f : Mix ℝ} {σ : Edge → ℝ}
  {i j k : I} {m : Data} {a w : ℂ} {p q r : ℝ}
  {M h : ℝ} {x y u v : E} {D : E → E}


theorem weights (T : Metric a w p q r M) :
    dot a a*p=p*r/M+p*q/M ∧ dot a w*q= -(q*r/M) ∧ dot a (a+w)*r=q*r/M ∧
    dot w a*p= -(p*r/M) ∧ dot w w*q=p*q/M+q*r/M ∧ dot w (a+w)*r=p*r/M := by
  have aw : dot w a=dot a w := by unfold dot;ring
  have sum (z : ℂ) : dot z (a+w)=dot z a+dot z w := by
    simp only [dot,Complex.add_re,Complex.add_im]
    ring
  rw [sum,sum,aw]
  have A := T.left
  have B := T.right
  have C := T.mixed
  have N := T.pos.ne'
  have eq1 : dot a a=(q+r)/M := by rw [←A];field_simp
  have eq2 : dot w w=(p+r)/M := by rw [←B];field_simp
  have eq3 : dot a w= -r/M := by rw [←C];field_simp
  rw [eq1,eq2,eq3]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem gap_sum (ι : ℝ →+* E) (x y : E) (a w : ℂ) :
    gap ι x y (a+w)=gap ι x y a+gap ι x y w := by
  simp only [gap,Complex.add_re,Complex.add_im,map_add]
  ring

theorem gap_deriv (law : Law D) (fixed : ∀ z, D (ι z)=0) (x y : E) (a : ℂ) :
    D (gap ι x y a)=gap ι (D x) (D y) a := by
  rw [gap,law.add,prodD law,prodD law,fixed,fixed,zero_mul,zero_mul,zero_add,zero_add,gap]

end
end Three.LineOrdered
