import ScaleBoundContraction

/-! With one free velocity and no equal partners, a single extra position equation remains after fixing the supporting plane. -/
namespace Three.ScaleBound
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Polynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
open RealPhase.Data.Frame


theorem positions (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0)
    (a : ¬algebraicRates S) (b : ¬m.isosceles S) :
    (positionEquations S).height≤3 :=
  (bound p).trans (by
    have k := (Projective.positions s p u n a b).2.1
    exact (add_le_add k (le_refl (1:ℕ∞))).trans (by norm_num))

theorem varying (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0)
    (a : ¬algebraicRates S) (b : ¬m.isosceles S) (l : ℓ≠0) (k : ¬onePlane S) :
    (positionEquations S).height≤1 := by
  have e := (NormalMotion.classify s p u n l a b).resolve_right
    (fun j => k ⟨_,l,j.2.2⟩)
  have i := bound p
  simpa only [e.1,Ideal.height_bot,zero_add] using i

theorem extensive (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) (a : ¬algebraicRates S)
    (b : ¬m.isosceles S) (l : ℓ≠0) (k : onePlane S) :
    (∀ r∈S, inPlane ℓ r) ∧ ((positionEquations S).height=2 ∨
      (positionEquations S).height=3) := by
  have e := (NormalMotion.classify s p u n l a b).resolve_left (fun j => j.2.2 k)
  refine ⟨e.2.2,?_⟩
  by_cases h : (positionEquations S).height=2
  · exact Or.inl h
  have d := lt_of_le_of_ne (Tilt.rank s p k) (Ne.symm h)
  apply Or.inr
  refine le_antisymm (positions s p u n a b) ?_
  rw [show (3:ℕ∞)=2+1 by norm_num]
  exact (ENat.add_one_le_iff (by simp)).mpr d

end
end Three.ScaleBound
