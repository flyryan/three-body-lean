import FibrePure

/-! An arbitrary nonempty proper algebraic family may have
components of different dimensions. Only the largest components
enter its height. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

theorem fifth_or_six (a : S ⊂ m.shell h ℓ) (c : m.algebraicOnEnergy h S)
    (u : m.Persists S) :
    6 ≤ (cartEquations S).height ∨
      (cartEquations S).height=5 ∧ ℓ=0 ∧
      ∃ Q∈(cartEquations S).minimalPrimes, Q.height=5 ∧
        (∃ r∈cartPiece S Q, area r≠0) ∧ planeRelation (cartPiece S Q) := by
  have l := extra_five a.1 (extra_of_closed a c)
  by_cases k : ∃ Q∈(cartEquations S).minimalPrimes, Q.height≤5
  · obtain ⟨Q,q,e⟩ := k
    have b := Ideal.height_mono q.1.2
    have r := le_antisymm e (l.trans b)
    obtain ⟨z,w,d⟩ := cartesian_fifth_component a.1 u q r
    exact Or.inr ⟨le_antisymm (b.trans e) l,z,Q,q,r,w,d⟩
  left
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun Q q => ?_
  have b : 5<Q.height := lt_of_not_ge (fun j => k ⟨Q,q,j⟩)
  rw [show (6:ℕ∞)=5+1 by norm_num]
  exact (ENat.add_one_le_iff (by simp)).mpr b

theorem fifth_complete (a : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=5) (c : m.algebraicOnEnergy h S) :
    m.Persists S ↔ ℓ=0 ∧ (∃ r∈S, area r≠0) ∧
      ∃ F : MvPolynomial (Fin 3) ℝ, (∃ x y : V ℝ, MvPolynomial.eval (x ×₃ y) F≠0) ∧
        ∀ r∈S, ∀ b : ℝ, MvPolynomial.eval (b • ((r.1.b-r.1.a) ×₃ (r.1.c-r.1.b))) F=0 :=
  fifth_classification a p t c

end
end Three.RealPhase.Data
