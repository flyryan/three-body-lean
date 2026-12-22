import RadialRelation

/-! Reducible sets and nonclosed sets. Components may have different
heights. The equation for the union can be a product. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial MvPolynomial Restriction

variable {ι : Type} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {w : Snapshot → ι → ℝ}

lemma combine (U : Finset (Ideal CartesianRing))
    (b : ∀ Q∈U, Relation w (cartPiece S Q)) :
    ∃ f : MvPolynomial ι ℝ, f≠0 ∧ ∀ Q∈U, ∀ r∈cartPiece S Q, eval (w r) f=0 := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert Q U _ ih =>
    obtain ⟨f,n,u⟩ := b _ (Finset.mem_insert_self _ _)
    obtain ⟨g,y,t⟩ := ih (fun _ k => b _ (Finset.mem_insert_of_mem k))
    refine ⟨f*g,mul_ne_zero n y,?_⟩
    intro P i r j
    rcases Finset.mem_insert.mp i with rfl|k
    · rw [map_mul,u r j,zero_mul]
    rw [map_mul,t P k r j,mul_zero]

lemma cover (b : ∀ Q∈(cartEquations S).minimalPrimes, Relation w (cartPiece S Q)) :
    Relation w S := by
  classical
  have v := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (cartEquations S)
  obtain ⟨f,n,t⟩ := combine v.toFinset (fun _ k => b _ (v.mem_toFinset.mp k))
  refine ⟨f,n,?_⟩
  intro r j
  obtain ⟨Q,q,y⟩ := cartPiece_cover j
  exact t Q (v.mem_toFinset.mpr q) r y

theorem zero (s : S ⊆ m.shell h 0) (u : m.Persists S) (e) :
    Relation (four e) S ↔ Shape.extra m h 0 S := by
  refine ⟨fun k => signifies s (single_mem e) (single_clear m h 0 e) ((four_iff s e).mp k),?_⟩
  intro z
  apply cover
  intro Q q
  have c := cartPiece_sub s Q
  exact (four_iff c e).mpr (prime_zero c (by rw [cartPiece_equations s q];exact q.1.1)
    (Shape.persists s u q) ((Shape.union s).mp z _ q) e)

theorem nonzero (s : S ⊆ m.shell h ℓ) (l : ℓ≠0) (u : m.Persists S) :
    Relation six S ↔ Shape.extra m h ℓ S := by
  refine ⟨fun k => signifies s all_mem (all_clear m h l) ((six_iff s).mp k),?_⟩
  intro z
  apply cover
  intro Q q
  have c := cartPiece_sub s Q
  exact (six_iff c).mpr (prime_nonzero c l (by rw [cartPiece_equations s q];exact q.1.1)
    (Shape.persists s u q) ((Shape.union s).mp z _ q))

theorem zero_level (s : S ⊆ m.shell h 0) (u : m.Persists S) (e) :
    Relation (four e) S ↔ 6≤(cartEquations S).height ∧
      ∀ Q∈(cartEquations S).minimalPrimes, Q.height=6 → ¬onePlane (cartPiece S Q) := by
  rw [zero s u,Shape.mixed s u]
  simp

theorem nonzero_level (s : S ⊆ m.shell h ℓ) (l : ℓ≠0) (u : m.Persists S) :
    Relation six S ↔ 6≤(cartEquations S).height :=
  (nonzero s l u).trans (Shape.nonzero_mixed s l u)

theorem closed (s : S ⊆ m.shell h ℓ) (l : ℓ≠0) (b : m.algebraicOnEnergy h S) (u : m.Persists S) :
    Relation six S ↔ S ⊂ m.shell h ℓ :=
  (nonzero s l u).trans (Shape.proper s l b u)

#print axioms zero_level
#print axioms nonzero_level
#print axioms closed
end
end Three.RealPhase.Data.Radial
