import IsoStartLaunch

/-! The difference-five case on an actual motion has two independent positions and one free velocity. -/
namespace Three.IsoStart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample IsoDegrees Stretch
variable {m : Data} {h : ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem counts_iff (c : m.CartesianMotion I p v) (i : s∈I) (k : m.angular (p s) (v s)=0) :
    test m (p s,v s) ↔
      (cartEquations (arc I p v)).height=9 ∧ (positionEquations (arc I p v)).height=4 := by
  rw [←exact_arc c i k,five]
  constructor
  · intro j
    obtain ⟨a,b⟩:=(middle_case (at_level c i) (arc_prime c i) j).1
    rcases free_axes c i k (fun u=>b (u a)) with ⟨x,y,_⟩|⟨x,y,_⟩
    · rw [x,y] at j;norm_num at j
    exact ⟨x,y⟩
  rintro ⟨x,y⟩
  rw [x,y]
  norm_num

theorem consequences (c : m.CartesianMotion I p v) (i : s∈I) (k : m.angular (p s) (v s)=0)
    (j : test m (p s,v s)) :
    let A:=arc I p v
    let S:=hull m (p s,v s)
    oneFreeRate A ∧ ¬algebraicRates A ∧
      ∃ t w, FixedAxes m S t w ∧ FixedAxes m A t w := by
  dsimp only
  have e:=(exact_arc c i k).mpr j
  obtain ⟨x,y⟩:=(middle_case (at_level c i) (arc_prime c i) e).1
  have b : ¬algebraicRates (arc I p v) := fun l=>y (l x)
  refine ⟨middle_case (at_level c i) (arc_prime c i) e,b,?_⟩
  rcases free_axes c i k b with ⟨z,_⟩|⟨_,_,_,g⟩
  · rw [(counts_iff c i k).mp j |>.1] at z
    norm_num at z
  exact g

end
end Three.IsoStart
