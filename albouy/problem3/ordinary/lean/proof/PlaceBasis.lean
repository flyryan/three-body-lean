import PlaceMember

/-! Orthogonalize any two given velocity directions with coefficients fixed by the vertical change. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {c : ℝ →+* E} {m : Data} {Z : E → E}
  {t : Edge} {p : Bool → V E} {u v : Idx → E}


def factor (m : Data) (c : ℝ →+* E) (u v : Idx → E) :=
  -(weight m c v u/weight m c u u)

def ortho (m : Data) (c : ℝ →+* E) (u v : Idx → E) := v+factor m c u v • u

lemma adjust [LinearOrder E] [IsStrictOrderedRing E]
    (m : Data) (d : Delta c Z) (a : Along t p u) (b : Along t p v)
    (i : Z ∘ u=0) (j : Z ∘ v=0)
    (n : u≠0) (f : ∀ x : E, v≠x • u) : Basis m c Z t p u (ortho m c u v) := by
  have h := d.law
  have z : Z (factor m c u v)=0 := by
    rw [factor,h.neg,fixDiv h (fixed h d.fixed j i) (fixed h d.fixed i i),neg_zero]
  refine ⟨a,?_,i,Oval.change h j i z,n,?_,?_⟩
  · simpa only [one_smul,ortho] using combine (a:=(1:E)) (b:=factor m c u v) b a
  · intro x e
    exact f (x-factor m c u v) (by rw [sub_smul,←e,ortho,add_sub_cancel_right])
  rw [ortho,sym,Oval.lin,Oval.coeff,factor,neg_mul,div_mul_cancel₀ _ (Oval.positive m c n).ne',
    add_neg_cancel]

lemma sameSpan {q : Idx → E} (m : Data) (c : ℝ →+* E)
    (h : ∃ x y : E, q=x • u+y • v) : ∃ x y : E, q=x • u+y • ortho m c u v := by
  obtain ⟨x,y,rfl⟩ := h
  refine ⟨x-y*factor m c u v,y,?_⟩
  rw [ortho,sub_smul,smul_add,smul_smul]
  abel

end
end Three.Place
