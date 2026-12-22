import LevelListOrder

/-! The bracket acts linearly and removes its own pivot from a finite sum. -/
namespace Three.LevelList
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelRatio Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {f g : Phase} {r : Snapshot} {n : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


def combo (s : Finset ι) (F : ι → Phase) (w : ι → ℝ) :=
  ∑ i ∈ s, sc (w i) * F i

theorem add (m : Data) (g f z : Phase) :
    LevelRatio.bracket m g (f+z) = LevelRatio.bracket m g f + LevelRatio.bracket m g z := by
  unfold LevelRatio.bracket
  rw [m.law.add]
  ring

theorem scalar (m : Data) (g f : Phase) (t : ℝ) :
    LevelRatio.bracket m g (sc t * f) = sc t * LevelRatio.bracket m g f := by
  unfold LevelRatio.bracket
  rw [prodD m.law,show m.derivative (sc t) = 0 from m.Dconst t]
  ring

theorem mix (m : Data) (g : Phase) (s : Finset ι) (F : ι → Phase) (w : ι → ℝ) :
    LevelRatio.bracket m g (combo s F w) = combo s (fun i => LevelRatio.bracket m g (F i)) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LevelRatio.bracket,combo,m.law.zero]
  | @insert i s j k =>
    unfold combo at *
    rw [Finset.sum_insert j,Finset.sum_insert j,add,k,scalar]

theorem mix_erase [DecidableEq ι] (m : Data) {s : Finset ι} {i : ι}
    (a : i ∈ s) (F : ι → Phase) (w : ι → ℝ) :
    LevelRatio.bracket m (F i) (combo s F w) =
      combo (s.erase i) (fun j => LevelRatio.bracket m (F i) (F j)) w := by
  rw [mix]
  unfold combo
  rw [←Finset.add_sum_erase s _ a]
  have h : LevelRatio.bracket m (F i) (F i) = 0 := by unfold LevelRatio.bracket; ring
  simp only [h,mul_zero,zero_add]

end
end Three.LevelList
