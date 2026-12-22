import OvalShare

/-! Specializing polynomial expressions, directed sides and the positive quadratic form. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {A E F : Type} [CommRing A] [Field E] [Field F]
  {φ : A →+* E} {ψ : A →+* F} {g : ℝ →+* E} {l : ℝ →+* F}
  {ι : Type} {x u : ι → E} {y v : ι → F}


open MvPolynomial

def Together (φ : A →+* E) (ψ : A →+* F) (x : ι → E) (y : ι → F) :=
  ∀ i, Share φ ψ (x i) (y i)

namespace Together

lemma same (φ : A →+* E) (ψ : A →+* F) (x : ι → A) : Together φ ψ (φ ∘ x) (ψ ∘ x) :=
  fun i => Share.common φ ψ (x i)
lemma scales {a : E} {b : F} (e : Share φ ψ a b) (p : Together φ ψ x y) :
    Together φ ψ (a • x) (b • y) := fun i => e.mul (p i)
lemma add (p : Together φ ψ x y) (q : Together φ ψ u v) :
    Together φ ψ (x+u) (y+v) := fun i => (p i).add (q i)
lemma sub (p : Together φ ψ x y) (q : Together φ ψ u v) :
    Together φ ψ (x-u) (y-v) := fun i => (p i).sub (q i)

lemma eval (s : ∀ a, Share φ ψ (g a) (l a)) (p : Together φ ψ x y)
    (f : MvPolynomial ι ℝ) : Share φ ψ (eval₂ g x f) (eval₂ l y f) := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [eval₂_C,eval₂_C];exact s _
  | add f k i j => rw [eval₂_add,eval₂_add];exact i.add j
  | mul_X f k i => rw [eval₂_mul,eval₂_mul,eval₂_X,eval₂_X];exact i.mul (p k)

lemma dot {b c : V E} {a d : V F} (p : Together φ ψ b a) (q : Together φ ψ c d) :
    Share φ ψ (b ⋆₃ c) (a ⋆₃ d) :=
  ((Share.mul (p 0) (q 0)).add ((p 1).mul (q 1))).add ((p 2).mul (q 2))

variable {r b : Idx → E} {a d : Idx → F}

lemma axis (p : Together φ ψ r a) (t : Edge) (j) :
    Together φ ψ (Axial.axis t j r) (Axial.axis t j a) := by
  have x : Together φ ψ (B .x r) (B .x a) := fun i => p (.inl i)
  have y : Together φ ψ (B .y r) (B .y a) := fun i => p (.inr i)
  cases j
  · cases t
    · exact x
    · exact y
    exact x.add y
  cases t
  · exact (x.add y).add y
  · exact (x.add x).add y
  exact x.sub y

lemma metric (s : ∀ z, Share φ ψ (g z) (l z)) (p : Together φ ψ r a)
    (q : Together φ ψ b d) (m : Data) :
    Share φ ψ (weight m g r b) (weight m l a d) := by
  have u (t : Edge) (z : ℝ) : Share φ ψ (g z*(B t r ⋆₃ B t b)) (l z*(B t a ⋆₃ B t d)) :=
    (s _).mul ((p.axis t false).dot (q.axis t false))
  exact ((u .x _).add (u .y _)).add (u .z _)
end Together

end
end Three.Oval
