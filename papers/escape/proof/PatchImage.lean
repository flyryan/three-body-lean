import PatchPrime

/-! An open set of values admits no nontrivial polynomial relation. -/
namespace Three.Patch
noncomputable section
open MvPolynomial RealPhase RealPhase.Data Filter Topology
variable {n : ℕ} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

def observeAt (v : Fin n → CartesianRing) (r : Snapshot) : Fin n → ℝ :=
  fun i => eval (cartVars r) (v i)

lemma evaluate (v : Fin n → CartesianRing) (r : Snapshot) :
    (eval (cartVars r)).comp (eval₂Hom C v) = eval (observeAt v r) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, eval₂Hom_C, eval_C, eval_C]
  · intro i
    rw [RingHom.comp_apply, eval₂Hom_X', eval_X]
    rfl

def room (S : Set Snapshot) (v : Fin n → CartesianRing) : Prop :=
  ∃ z, (observeAt v '' S) ∈ 𝓝 z

lemma free {v : Fin n → CartesianRing} (r : room S v) :
    Radial.Free C (cartEquations S) v := by
  obtain ⟨z,g⟩ := r
  intro f e
  apply Frame.independent g
  rintro _ ⟨x,u,rfl⟩
  rw [← evaluate]
  exact cart_iff.mp e x u

theorem cost {v : Fin n → CartesianRing} (r : room S v) {k : ℕ} (d : 12≤n+k) :
    (cartEquations S).height ≤ ↑k := by
  apply count (free r)
  simpa only [Idx, Fintype.card_sum, Fintype.card_fin] using d

end
end Three.Patch
