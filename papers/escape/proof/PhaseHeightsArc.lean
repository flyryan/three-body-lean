import PhaseHeightsActive

/-! Complete classification of the two heights, including the fixed-position planes. -/
namespace Three.PhaseHeights
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def profile (m : Data) (ℓ : V ℝ) (S : Set Snapshot) :=
  (ℓ=0 ∧ (cartEquations S).height=9 ∧ (positionEquations S).height=4 ∧
    ∃ t w, Stretch.FixedAxes m S t w ∧ ∀ q, (∀ f∈positionEquations S,MvPolynomial.eval q f=0)
      ↔ ∃ a b, q=Stretch.spanOf t w a b) ∨
  (ℓ≠0 ∧ (cartEquations S).height=8 ∧ (positionEquations S).height=3 ∧
    ∃ t j, Pattern m t j ℓ S ∧ PhaseSpace.Exact t j ℓ S)

theorem profile_iff (c : m.CartesianMotion I p v) (i : s∈I) :
    PhaseStart.test m (p s,v s) ↔ profile m (m.angular (p s) (v s)) (arc I p v) := by
  constructor
  · intro j
    by_cases z : m.angular (p s) (v s)=0
    · have k:=(IsoStart.exact_arc c i z).mp ((PhaseStart.exact_arc c i).mpr j)
      have h:=(IsoStart.counts_iff c i z).mp k
      obtain ⟨_,_,t,w,_,a⟩:=IsoStart.consequences c i z k
      exact .inl ⟨z,h.1,h.2,t,w,a,a.exact⟩
    exact .inr ⟨z,rotated c i z j⟩
  intro v
  apply (PhaseStart.exact_arc c i).mp
  unfold IsoStart.five
  rcases v with ⟨_,x,y,_⟩|⟨_,x,y,_⟩ <;> rw [x,y] <;> norm_num

theorem counts (c : m.CartesianMotion I p v) (i : s∈I) :
    let S:=arc I p v
    (PhaseStart.test m (p s,v s) ↔
      ((cartEquations S).height=9 ∧ (positionEquations S).height=4) ∨
      ((cartEquations S).height=8 ∧ (positionEquations S).height=3)) := by
  dsimp only
  constructor
  · intro h
    rcases (profile_iff c i).mp h with ⟨_,x,y,_⟩|⟨_,x,y,_⟩
    · exact .inl ⟨x,y⟩
    exact .inr ⟨x,y⟩
  intro k
  apply (PhaseStart.exact_arc c i).mp
  unfold IsoStart.five
  rcases k with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] <;> norm_num

end
end Three.PhaseHeights
