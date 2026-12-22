import IsoStartMotion

/-! Starting-state criterion for five extra velocity constraints and the exact height pair on every ordinary zero-spin arc. -/
namespace Three.IsoStart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample IsoDegrees Stretch
variable {m : Data} {h : ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem decide (a : m.Valid r) (z : m.angular r.1 r.2=0) :
    (∃ I p v,(0:ℝ)∈I ∧ (p 0,v 0)=r ∧ m.CartesianMotion I p v) ∧
    ∀ {I p v s},m.CartesianMotion I p v → s∈I → (p s,v s)=r →
      let A:=arc I p v
      (five A ↔ test m r) ∧
      (test m r ↔ (cartEquations A).height=9 ∧ (positionEquations A).height=4) ∧
      (test m r → oneFreeRate A ∧ ¬algebraicRates A ∧
        ∃ t w,FixedAxes m (hull m r) t w ∧ FixedAxes m A t w) ∧
      (¬AlongLine r → ∀ t,Match m t {r} → Match m t A ∧
        (algebraicRates A ↔ IsoEqual.test r) ∧ (Full t A ↔ ¬IsoEqual.test r)) := by
  obtain ⟨I,p,v,i,d,e,k⟩:=m.local_existence a
  refine ⟨⟨I,p,v,i,Prod.ext d e,k⟩,?_⟩
  rintro J Q W s c j rfl
  exact ⟨exact_arc c j z,counts_iff c j z,consequences c j z,fun n _=>triangular c j z n⟩

end
end Three.IsoStart
