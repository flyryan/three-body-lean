import TurnPrimeFinal

/-! Polynomial growth under the derivation preserving the second coordinate. -/
namespace Three.TurnMonic
noncomputable section
open TurnField TurnProject LineField ZPlane LogPole LinePole Locus Polynomial
variable {K E : Type*} [Field K] [Field E] {ψ : K[X] →+* E}
  {D Z : E → E} {d : K → K} {p q : K[X]} {a : K} {x A : E}


theorem weighted (p : K[X]) (i : ℕ) :
    (X*derivative p).coeff i=p.coeff i*(i:K) := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem shrink (r : p ∣ q) (b : ∀ i,p.natDegree ≤ i → q.coeff i=0) :
    q=0 := by
  by_contra n
  exact (leadingCoeff_ne_zero.mpr n) (b q.natDegree (natDegree_le_of_dvd r n))

theorem fixed (s : Law d) (j : p.Monic) (e : p∣byCoeff s p) :
    byCoeff s p=0 := by
  apply shrink e
  intro i n
  rw [byCoeff_at]
  rcases n.eq_or_lt with rfl|v
  · rw [coeff_natDegree,j.leadingCoeff,s.one]
  rw [coeff_eq_zero_of_natDegree_lt v,s.zero]

def flow (s : Law d) (a : K) (p : K[X]) :=
  C (d a)*(X*derivative p)-C a*byCoeff s p

theorem read (s : Law d) (a : K) (p : K[X]) (i : ℕ) :
    (flow s a p).coeff i=d a*(p.coeff i*(i:K))-a*d (p.coeff i) := by
  rw [flow,coeff_sub,coeff_C_mul,weighted,coeff_C_mul,byCoeff_at]

theorem law (s : Law d) (j : p.Monic) (e : p∣flow s a p) :
    flow s a p=C ((p.natDegree:K)*d a)*p := by
  apply sub_eq_zero.mp
  apply shrink (dvd_sub e (dvd_mul_left _ _))
  intro i n
  rw [coeff_sub,read,coeff_C_mul]
  rcases n.eq_or_lt with rfl|v
  · rw [coeff_natDegree,j.leadingCoeff,s.one]
    ring
  rw [coeff_eq_zero_of_natDegree_lt v,s.zero]
  ring

end
end Three.TurnMonic
