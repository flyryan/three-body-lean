import FastGridSpan

/-! Products of finite separated rows keep their exact Newtonian derivative. -/
namespace Three.FastGrid
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data MvPolynomial
variable {m : Data} {n : ℕ} {c : Fin n → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {p v : ℝ → Triple} {F G P Q : Code n}
variable {x : ℝ → Block n} {l r : ℝ}


open FastTerms
variable {F₀ P₀ G₀ Q₀ : Signal} {a : ℝ}
variable {f g : Phase} {b d u w : ℝ → ℝ}

theorem pure_mul (j : b ∈ span x) (k : ∀ t ∈ I, HasDerivAt b (d t) t)
    (r : u ∈ span x) (q : ∀ t ∈ I, HasDerivAt u (w t) t) :
    SumOf m a I (span x) (term f b * term g u)
      (rate m a f b d * term g u + term f b * rate m a g u w) := by
  have h : ∀ t ∈ I, HasDerivAt (b*u) ((d*u + b*w) t) t :=
    fun t v => (k t v).mul (q t v)
  have y : term f b * term g u = term (f*g) (b*u) := by
    ext z t
    simp only [Pi.mul_apply,FastTerms.term,map_mul]
    ring
  have z : rate m a f b d * term g u + term f b * rate m a g u w =
      rate m a (f*g) (b*u) (d*u + b*w) := by
    ext z t
    simp only [Pi.mul_apply,Pi.add_apply,FastTerms.term,rate,prodD m.law,map_add,map_mul]
    ring
  rw [y,z]
  exact .atom _ (mem_mul j r) h

theorem times (h : SumOf m a I (span x) F₀ P₀) (k : SumOf m a I (span x) G₀ Q₀) :
    SumOf m a I (span x) (F₀*G₀) (P₀*G₀ + F₀*Q₀) := by
  induction h with
  | atom f j v =>
    induction k with
    | atom g w s => exact pure_mul j v w s
    | plus _ _ t u =>
      rw [mul_add,mul_add,mul_add,add_add_add_comm]
      exact .plus t u
  | plus _ _ t u =>
    rw [add_mul,add_mul,add_mul,add_add_add_comm]
    exact .plus t u

end
end Three.FastGrid
