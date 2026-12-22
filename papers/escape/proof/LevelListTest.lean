import LevelListPivot

/-! A common polynomial exception for the shortest independent derivative test on a whole level. -/
namespace Three.LevelList
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelRatio Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {f g : Phase} {r : Snapshot} {n : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


theorem flat (q : f ∈ equationsOf (m.shell h ℓ)) (v : r ∈ m.shell h ℓ) (n : ℕ) :
    contact m r n f := by
  intro i bound
  clear bound
  have y : m.derivative^[i] f ∈ equationsOf (m.shell h ℓ) := by
    induction i with
    | zero => exact q
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact joint_invariant (m.shell_minimal h ℓ) _ ih
  exact y _ ⟨r,v,rfl⟩

variable [Fintype ι]

theorem common (m : Data) (h : ℝ) (l : ℓ ≠ 0) (F : ι → Phase) :
    ∃ b : Phase, b ∉ equationsOf (m.shell h ℓ) ∧
      ∀ r ∈ m.shell h ℓ, observe (relative r) b ≠ 0 →
        sufficient m.derivative (observe (relative r)) sc F
          (equationsOf (m.shell h ℓ)) (Fintype.card ι) := by
  obtain ⟨b,j,g⟩ := pivot (m:=m) (h:=h) l Finset.univ F
  exact ⟨b,j,fun z u t w => ⟨g z u t w,fun k => flat k u _⟩⟩

theorem least {F : ι → Phase} (v : r ∈ m.shell h ℓ)
    (a : separates sc F (equationsOf (m.shell h ℓ)))
    (u : sufficient m.derivative (observe (relative r)) sc F
      (equationsOf (m.shell h ℓ)) n) : Fintype.card ι ≤ n :=
  Window.necessary (g:=sc) m.law m.Dconst (read_scalar v.1) a u

end
end Three.LevelList
