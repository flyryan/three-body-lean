import RightMassCubic

/-! Choose which leg to put first, including the two-to-one mass case. -/
namespace Three.RightMass
noncomputable section
open Three RatioLocal 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s}


variable [LinearOrder E] [IsStrictOrderedRing E]

theorem valid (g : 0<h) (j : 3*h<2*a)
    (k : (3≤2*a ∧ a≠3) ∨ a=3/4) : Allowed a h := by
  rcases k with ⟨b,c⟩|rfl
  · refine ⟨?_,(high g b j).ne',sub_ne_zero.mpr c,?_,?_,?_,fun e=>?_⟩ <;> intro v <;> linarith
  exact ⟨by intro v;linarith,(low g).ne,by norm_num,by intro v;linarith,
    by intro v;linarith,by intro v;linarith,by intro e;linarith⟩

def order (u v : E) := (v≤u ∧ u≠2*v) ∨ 2*u=v

omit [IsStrictOrderedRing E] in
lemma choose (u v : E) : order u v ∨ order v u := by
  rcases le_total u v with e|e
  · by_cases j:v=2*u
    · exact .inl (.inr j.symm)
    exact .inr (.inl ⟨e,j⟩)
  by_cases j:u=2*v
  · exact .inr (.inr j.symm)
  exact .inl (.inl ⟨e,j⟩)

theorem mass (g : 0<k) (p : 0<u) (n : 0<v) (o : order u v) :
    Allowed (3*u/(2*v)) (u/(k+v)) ∧ 2*(v/(k+v))*(3*u/(2*v))=3*(u/(k+v)) := by
  refine ⟨valid (by positivity) ?_ ?_,by field_simp⟩
  · field_simp
    nlinarith [mul_pos p g]
  rcases o with ⟨m,l⟩|h
  · left
    constructor
    · field_simp;linarith
    intro e
    field_simp at e
    exact l (by linarith)
  right
  field_simp
  linarith

end
end Three.RightMass
