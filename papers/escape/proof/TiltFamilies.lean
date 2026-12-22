import TiltResult

/-! Reducible families. A common polynomial on plane directions
forces a single common plane at nonzero angular momentum. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  (s : S ⊆ m.shell h ℓ) (c : m.algebraicOnEnergy h S)
  (t : ∀ Q∈(cartEquations S).minimalPrimes, Q.height=6)

lemma plane_proper (k : S ⊆ m.shell h ℓ) (b : planeRelation S) : S ⊂ m.shell h ℓ := by
  refine ⟨k,fun g => ?_⟩
  have p := m.shell_minimal h ℓ
  exact (horizontal_iff shell_valid p.1.1).mpr (plane_position (plane_sub g b))
    (shell_horizontal p).2

include s c t
theorem six_pure_all :
    (m.Persists S ∧ planeRelation S) ↔
      ∀ Q∈(cartEquations S).minimalPrimes, onePlane (cartPiece S Q) := by
  have a (Q) (q : Q∈(cartEquations S).minimalPrimes) :=
    six_orientation (cartPiece_sub s Q) (by rw [cartPiece_equations s q];exact q.1.1)
      (by rw [cartPiece_equations s q];exact t Q q) (piece_closed s c q)
  constructor
  · rintro ⟨u,b⟩ Q q
    exact (a Q q).mp ⟨(persists_pieces s c).mp u Q q,plane_sub (fun _ k => k.1) b⟩
  intro w
  exact ⟨(persists_pieces s c).mpr (fun J j => ((a J j).mpr (w J j)).1),
    plane_union fun J j => one_relation (w J j)⟩

theorem six_pure_normal (l : ℓ≠0) :
    (m.Persists S ∧ planeRelation S) ↔ ∀ r∈S, Frame.inPlane ℓ r := by
  constructor
  · rintro ⟨u,b⟩ r i
    obtain ⟨Q,q,z⟩ := cartPiece_cover i
    have a := cartPiece_equations s q
    exact Tilt.normal (cartPiece_sub s Q) (by rw [a];exact q.1.1)
      (by rw [a];exact t Q q) ((persists_pieces s c).mp u Q q) l (plane_sub (fun _ k => k.1) b) r z
  intro g
  exact (six_pure_all s c t).mpr (fun _ _ => ⟨_,l,fun _ k => g _ k.1⟩)

end
end Three.RealPhase.Data
