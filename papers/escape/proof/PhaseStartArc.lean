import PhaseStartTest

/-! The arc and the full invariant family through the start have the same answer. -/
namespace Three.PhaseStart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem classify (a : r∈m.shell h ℓ) :
    IsoStart.five (hull m r) ↔ test m r := by
  rw [family (level a) (cart_prime a) (persistent m r),test,
    aligned a.1,←LineLaunch.euler a.1,paired a.1,IsoEqual.exact_hull a.1]
  split <;> tauto

theorem exact_arc (c : m.CartesianMotion I p v) (i : s∈I) :
    IsoStart.five (arc I p v) ↔ test m (p s,v s) :=
  (IsoStart.transfer c i).trans (classify (at_level c i (holds i)))

theorem consequences (c : m.CartesianMotion I p v) (i : s∈I)
    (b : test m (p s,v s)) :
    oneFreeRate (arc I p v) ∧ ¬algebraicRates (arc I p v) := by
  have k:=middle_case (at_level c i) (arc_prime c i) ((exact_arc c i).mpr b)
  obtain ⟨l,a⟩:=k.1
  exact ⟨k,fun z=>a (z l)⟩

end
end Three.PhaseStart
