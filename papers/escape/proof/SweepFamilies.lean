import SweepSix

/-! Reducible and mixed physical sets. A componentwise lower bound
for persistent alignment, and a finite-plane characterization. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ} {Q : Ideal CartesianRing}

lemma six_on_piece (s : S ⊆ m.shell h ℓ) (u : m.Persists S)
    (q : Q∈(cartEquations S).minimalPrimes) (t : Q.height≤6) :
    ∃ r∈cartPiece S Q, area r≠0 := by
  have v := cartPiece_sub s Q
  have b : ∀ r∈cartPiece S Q, m.Valid r := fun _ j => (v j).1
  obtain ⟨P,p,_,e⟩ := piece_lift s q
  have f : equationsOf (cartPiece S Q)=P := by rw [←e,piece_equations p]
  apply noncollinear_six v
  · rw [f];exact p.1.1
  · rw [f]
    exact stable_prime sc m.law (invariant_set (fun _ k => (s k).1) u) p
  · rwa [←cartesian_count b,cartPiece_equations s q]

theorem lineup_cost (s : S ⊆ m.shell h ℓ) (u : m.Persists S)
    (b : ∀ r∈S, area r=0) : 7≤(cartEquations S).height := by
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun Q q => ?_
  rw [show (7:ℕ∞)=6+1 by norm_num]
  apply (ENat.add_one_le_iff (by simp)).mpr
  by_contra! k
  obtain ⟨r,j,n⟩ := six_on_piece s u q k
  exact n (b _ j.1)

theorem six_pure (s : S ⊆ m.shell h 0) (c : m.algebraicOnEnergy h S)
    (t : ∀ Q∈(cartEquations S).minimalPrimes, Q.height=6) :
    (m.Persists S ∧ planeRelation S) ↔
      ∀ Q∈(cartEquations S).minimalPrimes, onePlane (cartPiece S Q) := by
  have a (Q) (q : Q∈(cartEquations S).minimalPrimes) :=
    six_zero (cartPiece_sub s Q) (by rw [cartPiece_equations s q];exact q.1.1)
      (by rw [cartPiece_equations s q];exact t Q q) (piece_closed s c q)
  constructor
  · rintro ⟨u,b⟩ Q q
    exact (a Q q).mp ⟨(persists_pieces s c).mp u Q q,plane_sub (fun _ k => k.1) b⟩
  intro w
  exact ⟨(persists_pieces s c).mpr (fun J j => ((a J j).mpr (w J j)).1),
    plane_union fun J j => one_relation (w J j)⟩

theorem six_finite (s : S ⊆ m.shell h 0) (c : m.algebraicOnEnergy h S)
    (t : ∀ Q∈(cartEquations S).minimalPrimes, Q.height=6)
    (u : m.Persists S) (b : planeRelation S) :
    ∃ W : Set (V ℝ), W.Finite ∧ (∀ n∈W, n≠0) ∧ ∀ r∈S, ∃ n∈W, Frame.inPlane n r := by
  classical
  have k := (six_pure s c t).mp ⟨u,b⟩
  let J := (cartEquations S).minimalPrimes
  have g : J.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  let : Finite J := g.to_subtype
  choose a p q using fun Q : J => k Q.val Q.property
  refine ⟨Set.range a,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨j,rfl⟩;exact p j
  intro r i
  obtain ⟨Q,w,j⟩ := cartPiece_cover i
  exact ⟨_,Set.mem_range_self (f:=a) ⟨Q,w⟩,q ⟨Q,w⟩ _ j⟩
end
end Three.RealPhase.Data
