import GramThreshold
import GramUnion

/-! At nonzero angular momentum every preserved family of height
at least six has a Gram equation. At zero the only exception in
that range is a height-six component in a single plane. -/
namespace Three.RealPhase.Data.Shape
noncomputable section
open Restriction
variable {m : Data} {ℓ : V ℝ} {h : ℝ} {S : Set Snapshot}

theorem prime (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime) (u : m.Persists S) :
    extra m h ℓ S ↔ 6≤(cartEquations S).height ∧
      (ℓ=0 → (cartEquations S).height=6 → ¬onePlane S) := by
  by_cases a : ℓ=0
  · subst ℓ
    rw [zero s p u]
    refine ⟨fun g => ⟨g.1,fun _ k z => g.2 k (one_relation z)⟩,?_⟩
    exact fun g => ⟨g.1,fun k z => g.2 rfl k (six_plane s p k u z)⟩
  rw [nonzero s a p u]
  exact ⟨fun v => ⟨v,fun e => (a e).elim⟩,And.left⟩

theorem mixed (s : S ⊆ m.shell h ℓ) (u : m.Persists S) :
    extra m h ℓ S ↔ 6≤(cartEquations S).height ∧
      (ℓ=0 → ∀ Q∈(cartEquations S).minimalPrimes, Q.height=6 → ¬onePlane (cartPiece S Q)) := by
  have f (Q) (q : Q∈(cartEquations S).minimalPrimes) :
      extra m h ℓ (cartPiece S Q) ↔
        6≤Q.height ∧ (ℓ=0 → Q.height=6 → ¬onePlane (cartPiece S Q)) := by
    have e := cartPiece_equations s q
    have k := prime (cartPiece_sub s Q) (by rw [e];exact q.1.1) (persists s u q)
    rwa [e] at k
  rw [union s]
  constructor
  · intro v
    refine ⟨?_,fun l Q q => ((f Q q).mp (v Q q)).2 l⟩
    rw [Ideal.height_eq_inf_minimalPrimes]
    exact le_iInf₂ fun Q q => ((f Q q).mp (v Q q)).1
  exact fun a Q q => (f Q q).mpr ⟨a.1.trans (Ideal.height_mono q.1.2),fun l => a.2 l Q q⟩

theorem nonzero_mixed (s : S ⊆ m.shell h ℓ) (l : ℓ≠0) (u : m.Persists S) :
    extra m h ℓ S ↔ 6≤(cartEquations S).height := by
  rw [mixed s u]
  exact ⟨And.left,fun v => ⟨v,fun e => (l e).elim⟩⟩

theorem proper (s : S ⊆ m.shell h ℓ) (l : ℓ≠0)
    (b : m.algebraicOnEnergy h S) (u : m.Persists S) :
    extra m h ℓ S ↔ S ⊂ m.shell h ℓ := by
  rw [nonzero_mixed s l u]
  refine ⟨fun v => lt_of_le_of_ne s ?_,fun v => proper_six s l u (extra_of_closed v b)⟩
  intro e
  rw [e,(m.shell_real h ℓ).2.2.2.2] at v
  norm_num at v

#print axioms mixed
#print axioms proper
end
end Three.RealPhase.Data.Shape
