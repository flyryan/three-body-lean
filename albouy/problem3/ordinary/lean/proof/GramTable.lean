import GramAll
import GramAxis

/-! A Gram equation is a polynomial in pairwise dot products.
Opposite entries of the symmetric matrix carry the same value. -/
namespace Three.Symmetry.Gram
noncomputable section
open MvPolynomial

variable {A ι : Type} [CommRing A] {b : Coordinates A} {f : ι → V A}
  {a : V A} {P : Ideal A} {D : A → A}

def entries (f : ι → V A) (ij : ι × ι) := f ij.1 ⋆₃ f ij.2
def table (c : ℝ →+* A) (f : ι → V A) :=
  eval₂Hom c (entries f)

lemma pairs (h : ∀ v∈b.C, ∃ i, f i=v) : b.Pairs (table b.c f).range := by
  constructor
  · intro r
    exact ⟨C r,eval₂Hom_C _ _ _⟩
  intro x k y l
  obtain ⟨i,rfl⟩ := h _ k
  obtain ⟨j,rfl⟩ := h _ l
  exact ⟨X (i,j),eval₂Hom_X' _ _ _⟩

lemma value (c : ℝ →+* A) (f : ι → V A) (r : A →+* ℝ)
    (v : ∀ t, r (c t)=t) (w : MvPolynomial (ι × ι) ℝ) :
    r (table c f w)=eval (entries (fun i => r ∘ f i)) w := by
  induction w using MvPolynomial.induction_on with
  | C x => rw [table,eval₂Hom_C,v,eval_C]
  | add p q u k => rw [map_add,map_add,map_add,u,k]
  | mul_X p i h =>
    rw [map_mul,map_mul,map_mul,h,eval_X,table,eval₂Hom_X',entries,map_dot]
    rfl

lemma motion (t : b.Rotation a D P) (h : ∀ i, f i∈b.C) :
    ∀ v∈(table b.c f).range, D v=0 := by
  rintro _ ⟨w,rfl⟩
  have pair (ij) : D (entries f ij)=0 := by
    have m (i) : RealPhase.Moves D 0 a (f i) := by
      rw [RealPhase.Moves,RealPhase.turn,zero_smul,zero_add,t.turns _ (h i)]
    simpa [entries] using (m ij.1).dot t.law (m ij.2)
  induction w using MvPolynomial.induction_on with
  | C x => rw [table,eval₂Hom_C,t.base]
  | add p q u k => rw [map_add,t.law.add,u,k,add_zero]
  | mul_X p i u =>
    rw [map_mul,prodD t.law,u,zero_mul,zero_add,table,eval₂Hom_X',pair,mul_zero]

lemma Coordinates.Pairs.det {S} (s : b.Pairs S) :
    (b.x ×₃ b.y) ⋆₃ (b.x ×₃ b.y)∈S := by
  rw [cross_sq]
  exact S.sub_mem (S.mul_mem (s.dot _ b.hx _ b.hx) (s.dot _ b.hy _ b.hy))
    (S.pow_mem (s.dot _ b.hx _ b.hy) 2)

end
end Three.Symmetry.Gram
