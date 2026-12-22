import IsoStartFamily

/-! Decision from the starting positions, velocities and masses alone. -/
namespace Three.IsoStart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample IsoDegrees Stretch
variable {m : Data} {h : ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


open scoped Classical

def test (m : Data) (r : Snapshot) : Prop :=
  if AlongLine r then ¬LineLaunch.test m r else m.isosceles {r} ∧ ¬IsoEqual.test r

theorem aligned (a : r∈m.shell h 0) : Straight (hull m r) ↔ AlongLine r :=
  ⟨fun l => l.fixed (level a) (first_order (fun _ j=>j.1) (persistent m r)) r (seed a.1),
    straight a.1⟩

theorem classify (a : r∈m.shell h 0) : five (hull m r) ↔ test m r := by
  rw [family (level a) (cart_prime a) (persistent m r),test,aligned a,
    IsoJets.through_state a,IsoEqual.exact_hull a.1,←LineLaunch.euler a.1]

theorem transfer (c : m.CartesianMotion I p v) (i : s∈I) :
    five (arc I p v) ↔ five (hull m (p s,v s)) := by
  rw [five,five,(same_equations c i).1,(same_equations c i).2]

theorem exact_arc (c : m.CartesianMotion I p v) (i : s∈I)
    (k : m.angular (p s) (v s)=0) :
    five (arc I p v) ↔ test m (p s,v s) :=
  (transfer c i).trans (classify (h:=m.energy (p s) (v s)) ⟨Trace.valid c _ (holds i),rfl,k⟩)

end
end Three.IsoStart
