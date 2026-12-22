import LineBalanceField

/-! Incompatibility of the global order and local equations for an Euler root of degree five. -/
namespace Three.LineBalance
noncomputable section
open Polynomial
variable {a b c t q : ℝ}


theorem obstruct {K : Subfield ℝ} {N : ℕ} {k d u v : ℤ}
    (r : Root a b c t) (ha : a∈K) (hb : b∈K) (hc : c∈K)
    (f : Five K t) (o : Balance a b c t N k d u v)
    (branch : (N:ℤ) ≤ k → ∃ q : ℝ, 1 ≤ q ∧
      slope a b c t * q^2 + (2+q)*first a b c t = 0) : False := by
  obtain ⟨q,h,e⟩ := branch ((r.separate ha hb hc f).order o).symm.le
  exact (r.no_high h).ne' e

/-- The needed global order is incompatible with a strict upper bound. -/
theorem reject {N : ℕ} {k d u v : ℤ}
    (r : Separate a b c t) (o : Balance a b c t N k d u v)
    (no : k < (N:ℤ)) : False :=
  no.ne (r.order o)

end
end Three.LineBalance
