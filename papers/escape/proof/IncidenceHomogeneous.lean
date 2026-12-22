import IncidencePrincipal

/-! The scaled area vectors split every normal equation into homogeneous component equations. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


lemma parts (w : ∀ t : ℝ, eval (t • n) F=0) (d : ℕ) :
    eval n (homogeneousComponent d F)=0 := by
  let g (k : ℕ) := eval n (homogeneousComponent k F)
  let s := Finset.range (F.totalDegree+1)
  let P : Polynomial ℝ := ∑ k∈s, Polynomial.C (g k)*Polynomial.X^k
  have h : P=0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero]
    have y : ∑ k∈s, eval (t • n) (homogeneousComponent k F)=0 := by
      rw [←map_sum,show ∑ k∈s, homogeneousComponent k F=F from sum_homogeneousComponent F,w]
    rw [←y]
    unfold P
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      (homogeneousComponent_isHomogeneous _ _).eval_smul,mul_comm]
  by_cases j : d∈s
  · have v : P.coeff d=g d := by
      unfold P
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow,Finset.sum_ite_eq,j,ite_true]
    rw [h,Polynomial.coeff_zero] at v
    exact v.symm
  have x : F.totalDegree<d := by
    simp only [s,Finset.mem_range,not_lt] at j
    omega
  rw [homogeneousComponent_eq_zero _ _ x,map_zero]

theorem Case.component (w : Case m h S) (k : F∈ideal S) (d : ℕ) :
    homogeneousComponent d F∈ideal S := by
  change atArea (homogeneousComponent d F)∈positionEquations S
  intro r j
  rw [Triple.pair,eval_area]
  exact parts (fun t => w.allowed j 1 t k) d

end
end Three.Incidence
