import ThinCover

/-! An exact countable cover of all arcs with extra polynomial identities. -/
namespace Three.Thin
noncomputable section
open Symmetry RealPhase RealPhase.Data _root_.Three.SixField
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {Q : Ideal Phase} {n : ℕ} {r : Snapshot}


variable {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}

theorem flight (l : ℓ≠0) (c : m.CartesianMotion I p v) (j : s∈I)
    (k : (p s,v s)∈m.shell h ℓ) :
    cartEquations (Trace.arc I p v) ≠ cartEquations (m.shell h ℓ) ↔
      ∃ S∈catalogue m h ℓ, (p s,v s)∈S := by
  rw [(Trace.same_equations c j).1]
  constructor
  · intro z
    exact (characterize l k).mp (fun e => z (congrArg cartEquations e))
  intro z e
  have d := eliminates z
  rw [e,(m.shell_real h ℓ).2.2.2.2] at d
  norm_num at d

/-- A single countable collection works for every ordinary flight
and every instant on the specified level. The conclusion concerns
polynomial identities on the whole arc, not topological density. -/
theorem ordinary (m : Data) (h : ℝ) {ℓ : V ℝ} (l : ℓ≠0) :
    ∃ C : Set (Set Snapshot), C.Countable ∧
      (∀ S∈C, S.Nonempty ∧ S ⊂ m.shell h ℓ ∧ m.Persists S ∧ m.algebraicOnEnergy h S ∧
        6≤(cartEquations S).height) ∧
      ∀ {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ},
        m.CartesianMotion I p v → s∈I → (p s,v s)∈m.shell h ℓ →
          (cartEquations (Trace.arc I p v) ≠ cartEquations (m.shell h ℓ) ↔
            ∃ S∈C, (p s,v s)∈S) :=
  ⟨catalogue m h ℓ,countable m h ℓ,fun _ k => properties k,
    fun c j k => flight l c j k⟩

end
end Three.Thin
