import LineFlexFinal

/-! Real coefficients for every mass normalization and directed edge -/
namespace Three.LineOrder
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex ComplexConjugate
variable {E : Type} [Field E] {c : ℝ →+* E} {a w : ℂ} {g : Mix E} {f : Mix ℝ} {σ : Edge → ℝ} {x y u v : E} {F : E → E} {m : Data} {h : ℝ}


structure Matched (c : ℝ →+* E) (g : Mix E) (f : Mix ℝ) : Prop where
  left : c f.a = g.a
  right : c f.b = g.b
  off : c f.c = g.c

lemma matched (l : g.Fits m c) : ∃ f, Matched c g f := by
  obtain ⟨a,i⟩ := l.ra
  obtain ⟨b,o⟩ := l.rb
  obtain ⟨d,j⟩ := l.rc
  have na : a ≠ 0 := fun k => g.na (i.symm.trans (by rw [k,map_zero]))
  have nb : b ≠ 0 := fun k => g.nb (o.symm.trans (by rw [k,map_zero]))
  exact ⟨⟨a,b,d,na,nb⟩,i,o,j⟩

lemma Matched.coords (l : Matched c g f) (i : I) :
    c (f.dir i) = g.dir i ∧ c (f.alt i) = g.alt i := by
  fin_cases i
  · exact ⟨l.left,map_zero c⟩
  · exact ⟨l.off,l.right⟩
  exact ⟨by change c (f.a+f.c) = g.a+g.c;rw [map_add,l.left,l.off],l.right⟩

def normal (f : Mix ℝ) (σ : Edge → ℝ) (i : I) : ℂ :=
  ⟨σ (Mix.edge i) * f.dir i,σ (Mix.edge i) * f.alt i⟩

lemma projections (l : Matched c g f) (σ : Edge → ℝ) (i : I) :
    c (normal f σ i).re = c (σ (Mix.edge i)) * g.dir i ∧
    c (normal f σ i).im = c (σ (Mix.edge i)) * g.alt i := by
  simp only [normal,map_mul,(l.coords i).1,(l.coords i).2,and_self]

end
end Three.LineOrder
