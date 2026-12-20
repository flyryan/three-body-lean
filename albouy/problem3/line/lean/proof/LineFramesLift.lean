import LineOrderedFinal

/-! Transfer the radial variation through an invertible real pair of gap forms. -/
namespace Three.LineFrames
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex LineOrder LineOrdered ComplexConjugate
variable {E L : Type} [Field E] [Field L] {ι : ℝ →+* E} {e : E →+* L}
  {j : ℂ →+* L} {a w : ℂ} {p q r M h : ℝ} {x y u v : E} {F : E → E} {D W : L → L}


lemma recover (i : LineNormals.independent a w) {U V : L} (b : ℝ →+* L)
    (h : gap b U V a=0) (k : gap b U V w=0) : U=0 ∧ V=0 := by
  have d := wedge i b (x:=1) (v:=1) (y:=0) (u:=0) (by simp)
  simp only [gap,mul_one,mul_zero,add_zero,zero_add] at d
  unfold gap at h k
  constructor
  · apply (mul_eq_zero.mp (show (b a.re*b w.im-b w.re*b a.im)*U=0 by
      linear_combination b w.im * h - b a.im * k)).resolve_left d
  apply (mul_eq_zero.mp (show (b a.re*b w.im-b w.re*b a.im)*V=0 by
    linear_combination b a.re * k - b w.re * h)).resolve_left d

lemma from_gaps (i : LineNormals.independent a w)
    (l : Law W) (g : ∀ z, W (e (ι z))=0)
    (u : W (e (gap ι x y a))=e (gap ι x y a))
    (v : W (e (gap ι x y w))=e (gap ι x y w)) :
    W (e x)=e x ∧ W (e y)=e y := by
  have h (z : ℂ) (b : W (e (gap ι x y z))=e (gap ι x y z)) :
      gap (e.comp ι) (W (e x)-e x) (W (e y)-e y) z=0 := by
    simp only [gap,map_add,map_mul,l.add,prodD l,g,RingHom.comp_apply] at b ⊢
    linear_combination b
  obtain ⟨f,r⟩ := recover i _ (h _ u) (h _ v)
  exact ⟨sub_eq_zero.mp f,sub_eq_zero.mp r⟩

end
end Three.LineFrames
