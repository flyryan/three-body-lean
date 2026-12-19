import RadialLift

/-! Adjoining a coordinate moved by a derivation that fixes the
earlier measurements preserves independence. -/
namespace Three.Radial
noncomputable section
open MvPolynomial
variable {A ι : Type} [CommRing A] {c : ℝ →+* A} {P : Ideal A} {v : ι → A}
  {f : A} {D : A → A}

def Still (D : A → A) (v : ι → A) : Prop := ∀ i, D (v i)=0

lemma Still.more (t : Still D v) (k : D f=0) : Still D (cons f v) := by
  rintro (_|i)
  · exact k
  exact t i

lemma fixed (d : Law D) (b : ∀ r, D (c r)=0) (k : Still D v) (g : MvPolynomial ι ℝ) :
    D (eval₂Hom c v g)=0 := by
  induction g using MvPolynomial.induction_on with
  | C r => rw [eval₂Hom_C,b]
  | add p q i j => rw [map_add,d.add,i,j,add_zero]
  | mul_X p i u => rw [map_mul,prodD d,u,eval₂Hom_X',k,zero_mul,mul_zero,add_zero]

theorem moving (p : P.IsPrime) (a : Free c P v) (d : Law D) (l : Maintains D P)
    (b : ∀ r, D (c r)=0) (k : Still D v) (w : D f∉P) : Free c P (cons f v) := by
  apply cons_free
  intro g t
  let e := eval₂Hom c v
  have r : ∀ x∈e.range, D x=0 := by
    rintro _ ⟨y,rfl⟩
    exact fixed d b k y
  have m : Polynomial.eval₂ e.range.subtype f (g.map e.rangeRestrict)∈P := by
    rw [Polynomial.eval₂_map]
    exact t
  apply AddMonoidAlgebra.ext
  apply DFunLike.ext
  intro i
  rw [Polynomial.coeff_zero]
  apply a
  have u := Symmetry.Gram.free c p d l r w _ m i
  rw [Polynomial.coeff_map] at u
  exact u

#print axioms moving
end
end Three.Radial
