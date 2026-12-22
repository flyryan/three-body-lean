import ExitResponseFinal

/-! Take the constant term of a relation as the scale tends to zero. -/
namespace Three.ExitBoundary
noncomputable section
open Filter Topology MvPolynomial 
variable {ι : Type} {A : ℝ→ℝ→ℝ} {W : ℝ→ℝ→ι→ℝ} {Z : ℝ→ι→ℝ}


def independent (Z : ℝ→ι→ℝ) :=
  ∀ f : MvPolynomial ι ℝ, (∀ᶠ s in atTop, eval (Z s) f=0) → f=0

def full (W : ℝ→ℝ→ι→ℝ) :=
  ∀ f : MvPolynomial ι ℝ, (∀ᶠ s in atTop,∀ᶠ t in 𝓝[>] (0:ℝ), eval (W s t) f=0) → f=0

def vanishes (A : ℝ→ℝ→ℝ) (W : ℝ→ℝ→ι→ℝ)
    (f : Polynomial (MvPolynomial ι ℝ)) :=
  ∀ᶠ s in atTop,∀ᶠ t in 𝓝[>] (0:ℝ), Polynomial.eval₂ (eval (W s t)) (A s t) f=0

def approaches (A : ℝ→ℝ→ℝ) (W : ℝ→ℝ→ι→ℝ) (Z : ℝ→ι→ℝ) :=
  ∀ᶠ s in atTop, Tendsto (A s) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), A s t≠0) ∧
    ∀ i, Tendsto (fun t=>W s t i) (𝓝[>] (0:ℝ)) (𝓝 (Z s i))

lemma eval_limit {E : Type} {l : Filter E} {x : E→ι→ℝ} {y : ι→ℝ}
    (a : ∀ i,Tendsto (fun t=>x t i) l (𝓝 (y i))) (f : MvPolynomial ι ℝ) :
    Tendsto (fun t=>eval (x t) f) l (𝓝 (eval y f)) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp only [eval_C]
    exact tendsto_const_nhds
  | add f g b c => simp only [map_add]; exact b.add c
  | mul_X f i b => simp only [map_mul,eval_X];exact b.mul (a i)

lemma limit {E : Type} {l : Filter E} {x : E→ι→ℝ} {y : ι→ℝ} {u : E→ℝ}
    (b : Tendsto u l (𝓝 0)) (a : ∀ i,Tendsto (fun t=>x t i) l (𝓝 (y i)))
    (f : Polynomial (MvPolynomial ι ℝ)) :
    Tendsto (fun t=>Polynomial.eval₂ (eval (x t)) (u t) f) l
      (𝓝 (Polynomial.eval₂ (eval y) (0:ℝ) f)) := by
  induction f using Polynomial.induction_on' with
  | add f g r k => simp only [Polynomial.eval₂_add]; exact r.add k
  | monomial n r =>
    simp only [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.eval₂_mul,
      Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
    exact (eval_limit a r).mul (b.pow n)

end
end Three.ExitBoundary
