import LineAllLaunch

/-! A criterion for remaining collinear, including rotating Euler motions. -/
namespace Three.LineAll
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineOrbit Filter Topology
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {ℓ : V ℝ}


open LineLaunch

theorem collinear (c : m.CartesianMotion I p v) (j : s∈I) :
    (∀ t∈I, area (p t,v t)=0) ↔
      LineLaunch.test m (p s,v s) ∨ AlongLine (p s,v s) := by
  have b := valid c _ (holds j)
  constructor
  · intro a
    by_cases e : LineLaunch.test m (p s,v s)
    · exact Or.inl e
    have z := (LineAll.ordinary c j a rfl (mt (on_motion c j).mpr e)).1
    have k : (p s,v s) ∈ m.shell (m.energy (p s) (v s)) 0 := ⟨b,rfl,z⟩
    have d := straight_hull c j a
    have f := d.fixed (level k)
      (first_order (fun _ i => (level k i).1) (persistent m (p s,v s)))
    exact Or.inr (f _ (seed b))
  rintro (a|a) t i
  · obtain ⟨r,g⟩ := (on_motion c j).mp a
    change x (p t).pair ×₃ y (p t).pair=0
    rw [show y (p t).pair=r • x (p t).pair from g _ (holds i),cross_scaled,cross_self,smul_zero]
  exact LineLaunch.straight b a _ (contains_arc c j (holds i))

end
end Three.LineAll
