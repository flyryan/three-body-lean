import FibrePrime

/-! Complete characterization at height five for prime ordinary
Cartesian vanishing ideals, on physical energy and angular levels. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {P : Ideal Phase}

theorem component_plane (s : S ⊆ m.shell h ℓ) (u : m.Persists S)
    (p : P∈(equationsOf S).minimalPrimes) (t : P.height=5) :
    ℓ=0 ∧ (∃ r∈piece S P, area r≠0) ∧
    ∃ F : Normals, F≠0 ∧ atArea F≠0 ∧ (∀ r∈piece S P, ∀ b : ℝ, MvPolynomial.eval (b • area r) F=0) ∧
      planeMap F∈P ∧ (∀ J : Ideal Phase, J.IsPrime → m.joint h ℓ≤J → J<P → planeMap F∉J) ∧
      P∈(m.joint h ℓ ⊔ Ideal.span {planeMap F}).minimalPrimes := by
  have a : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  have d : m.Invariant P := stable_prime sc m.law (invariant_set a u) p
  have q := (level_below s).trans p.1.2
  have z : ℓ=0 := by
    by_contra l
    have y := (joint_component l (level_below s) (invariant_set a u) p t.le).1
    rw [t] at y
    norm_num at y
  have b : ¬Horizontal P := by
    intro v
    have k := horizontal_gap p.1.1 v q d
    rw [t] at k
    norm_num at k
  exact ⟨z,noncollinear s p u t.le,imposed_plane s p u t.le b⟩

theorem fifth_necessary (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=5) (u : m.Persists S) :
    ℓ=0 ∧ (∃ r∈S, area r≠0) ∧ planeRelation S := by
  have a : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  have q := (same_prime s).mp p
  apply position_necessity s p t u
  apply (horizontal_iff a q).mp
  intro w
  have r := horizontal_gap q w (level_below s) (invariant_set a u)
  rw [←cartesian_count a,t] at r
  norm_num at r

/-- The hypothesis of a position equation has been eliminated. -/
theorem fifth_classification (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=5) (c : m.algebraicOnEnergy h S) :
    m.Persists S ↔ ℓ=0 ∧ (∃ r∈S, area r≠0) ∧ planeRelation S := by
  refine ⟨fifth_necessary s p t,?_⟩
  rintro ⟨rfl,w,v⟩
  exact position_sufficiency s p t c w v

end
end Three.RealPhase.Data
