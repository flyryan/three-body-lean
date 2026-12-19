import TraceStation

/-! For zero angular momentum and at most eight equations the only
possible (all,position) counts are (6,2), (8,2) and (8,3). -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Restriction
variable {m : Data} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}
  (c : m.CartesianMotion I p v) (j : s∈I)

include c j
lemma counts (l : m.angular (p s) (v s)=0)
    (t : (cartEquations (arc I p v)).height≤8) :
    let S := arc I p v
    let d := (positionEquations S).height
    let k := (cartEquations S).height
    (k=6 ∧ d=2) ∨ (k=8 ∧ (d=2 ∨ d=3)) := by
  dsimp only
  obtain ⟨q,b⟩ := arc_zero c j l
  have a := arc_prime c j
  have z := at_level c j
  have e := Tilt.rank z a q
  have y := arc_triangle c j l t
  rcases b with g|g
  · have r := Freedom.lower z a y
    rw [g] at r
    refine Or.inl ⟨g,le_antisymm ?_ e⟩
    exact (ENat.add_le_add_iff_right (by simp : (4:ℕ∞)≠⊤)).mp
      (r.trans (by norm_num : (6:ℕ∞)≤2+4))
  refine Or.inr ⟨le_antisymm t g,?_⟩
  by_cases i : (positionEquations (arc I p v)).height=2
  · exact Or.inl i
  have u : 3≤(positionEquations (arc I p v)).height :=
    (ENat.add_one_le_iff (by simp : (2:ℕ∞)≠⊤)).mpr (lt_of_le_of_ne e (Ne.symm i))
  obtain ⟨r,w,h⟩ := y
  have k := at_level c j (holds j)
  rw [(same_equations c j).2] at u ⊢
  rw [(same_equations c j).1] at t
  have f := (many_positions_cost (level k) (cart_prime k) (persistent m _)
    ⟨r,contains_arc c j w,h⟩ u).trans t
  exact Or.inr (le_antisymm ((ENat.add_le_add_iff_right (by simp : (5:ℕ∞)≠⊤)).mp
      (f.trans (by norm_num : (8:ℕ∞)≤3+5))) u)

theorem arc_small (l : m.angular (p s) (v s)=0)
    (t : (cartEquations (arc I p v)).height≤8) :
    let S := arc I p v
    let d := (positionEquations S).height
    let k := (cartEquations S).height
    (k=6 ∧ d=2) ∨
    (k=8 ∧ d=2 ∧ algebraicRates S ∧ finiteRates S) ∨
    (k=8 ∧ d=3 ∧ oneFreeRate S) := by
  have z := at_level c j
  have a := arc_prime c j
  rcases counts c j l t with g|⟨e,f|f⟩
  · exact .inl g
  · have b := (rates_iff a).mp (by rw [e,f];norm_num)
    exact .inr (.inl ⟨e,f,b,rates_finite z a b⟩)
  exact .inr (.inr ⟨e,f,middle_case z a (by rw [e,f];norm_num)⟩)

end
end Three.RealPhase.Data.Trace
