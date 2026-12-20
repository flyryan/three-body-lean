import EveryLevelFinal

/-! An ordinary motion cannot detect the equations of the entire spatial zero-spin level. -/
namespace Three.LevelCriterion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame EveryLevel LevelChart
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


theorem nonzero (a : m.CartesianMotion I Q V₀) (j : s ∈ I)
    (k : (Q s,V₀ s) ∈ m.shell h ℓ)
    (e : cartEquations (Trace.arc I Q V₀) = cartEquations (m.shell h ℓ)) : ℓ ≠ 0 := by
  rintro rfl
  have p := (Trace.arc_zero a j k.2.2).2
  rw [e,(m.shell_real h 0).2.2.2.2] at p
  norm_num at p

theorem necessary (b : Physical m h ℓ r) : ℓ ≠ 0 := by
  obtain ⟨I,Q,V,j,e,a⟩ := b.2.1
  exact nonzero a j (e ▸ b.1) (b.2.2.1 a j e).2

theorem exists_iff (m : Data) (h : ℝ) (ℓ : V ℝ) :
    (∃ r, Physical m h ℓ r) ↔ ℓ ≠ 0 :=
  ⟨fun ⟨_,a⟩ => necessary a, prescribe m h⟩

theorem typical_iff (m : Data) (h : ℝ) (ℓ : V ℝ) :
    widespread m h ℓ (Physical m h ℓ) ↔ ℓ ≠ 0 := by
  refine ⟨fun w => ?_,typical_launch m h⟩
  obtain ⟨_,_,_,p⟩ := LevelChart.choose w
  exact necessary p

end
end Three.LevelCriterion
