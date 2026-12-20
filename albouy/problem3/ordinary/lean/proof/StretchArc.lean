import StretchSingle

/-! The apparent eight-equation case with three position constraints cannot occur on any ordinary arc. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Restriction Ruler Stretch Axial
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}
  (c : m.CartesianMotion I p v) (j : s∈I)
include c j


theorem free_axes (l : m.angular (p s) (v s)=0) (n : ¬algebraicRates (arc I p v)) :
    let A := arc I p v
    let T := hull m (p s,v s)
    let k := (cartEquations A).height
    let d := (positionEquations A).height
    (k=6 ∧ d=2 ∧ onePlane A) ∨
    (k=9 ∧ d=4 ∧ oneFreeRate A ∧ ∃ t w, FixedAxes m T t w ∧ FixedAxes m A t w) := by
  dsimp only
  by_cases k : (cartEquations (arc I p v)).height=6
  · have u := counts c j l (k.le.trans (by norm_num))
    dsimp only at u
    rw [k] at u
    norm_num at u
    exact Or.inl ⟨k,u,(arc_zero c j l).1⟩
  obtain ⟨t,w,e⟩ := framed c j l n k
  have a := e.specialize (contains_arc c j) (same_equations c j).2
  have d := a.height (Tilt.pos_prime (at_level c j) (arc_prime c j))
  have f := nine c j l n d
  exact Or.inr ⟨f,d,middle_case (at_level c j) (arc_prime c j) (by rw [f,d];norm_num),t,w,e,a⟩

theorem eight_finite (l : m.angular (p s) (v s)=0)
    (k : (cartEquations (arc I p v)).height=8) :
    let A := arc I p v
    (positionEquations A).height=2 ∧ algebraicRates A ∧ finiteRates A := by
  dsimp only
  have a : algebraicRates (arc I p v) := by
    by_contra g
    rcases free_axes c j l g with ⟨f,_⟩|⟨f,_⟩ <;> rw [k] at f <;> norm_num at f
  have e := (rates_iff (arc_prime c j)).mpr a
  rw [k,show (8:ℕ∞)=2+6 by norm_num] at e
  exact ⟨le_antisymm ((ENat.add_le_add_iff_right (by simp : (6:ℕ∞)≠⊤)).mp e.ge)
    ((ENat.add_le_add_iff_right (by simp : (6:ℕ∞)≠⊤)).mp e.le),a,
    rates_finite (at_level c j) (arc_prime c j) a⟩

end
end Three.RealPhase.Data.Trace
