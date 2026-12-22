import SampleTupleFinal

/-! Use zero as a marker for spatial motion and a nonzero normal for a prescribed plane. -/
namespace Three.SampleMode
noncomputable section
open RealPhase ExitPlane ImpulseSieve SampleTerm SampleTuple ExitNormal RealPhase.Data
variable {ι : Type} {n : V ℝ} {x v : Point} {r : Snapshot} {X Y : Input ι Point}


def flat (n : V ℝ) (x : Point) :=
  edgeAt x .x ⋆₃ n = 0 ∧ edgeAt x .y ⋆₃ n = 0

def mode (n : V ℝ) (x v : Point) : Prop :=
  if n = 0 then ¬flat (pole v) x else flat n x ∧ flat n v

theorem flat_velocity (v : Point) : flat (pole v) v :=
  ⟨ExitColumn.dot_pole v _,ExitColumn.dot_pole v _⟩

theorem planar (e : n ≠ 0) : mode n x v ↔ lies n (x,v) := by
  rw [mode,ite_eq_right e,lies,sides e,sides e]
  rfl

theorem spatial : mode 0 x v → ∀ n : V ℝ, n ≠ 0 → ¬lies n (x,v) := by
  rw [mode,ite_eq_left rfl]
  rintro h n hn ⟨a,b⟩
  obtain ⟨w,j⟩ := axis hn b
  apply h
  rw [flat,j]
  obtain ⟨k,l⟩ := (sides hn).mp a
  rw [dot_mul,dot_mul,k,l,mul_zero]
  exact ⟨rfl,rfl⟩

theorem spatial_iff (e : pole v ≠ 0) :
    mode 0 x v ↔ ∀ n : V ℝ, n ≠ 0 → ¬lies n (x,v) := by
  refine ⟨spatial,?_⟩
  intro h
  rw [mode,ite_eq_left rfl]
  exact fun g => h _ e ⟨(sides e).mpr g,fixed v⟩

theorem actual_spatial (e : mode 0 (relative r).1 (relative r).2) :
    ExitSpatial.outside r :=
  fun _ j g => spatial e _ j ((actual j).mpr g)

end
end Three.SampleMode
