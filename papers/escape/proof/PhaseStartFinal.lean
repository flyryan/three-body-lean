import PhaseStartArc

/-! Exact decision from initial data for every energy and angular momentum. -/
namespace Three.PhaseStart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem decide (a : m.Valid r) :
    (∃ I p v,(0:ℝ)∈I ∧ (p 0,v 0)=r ∧ m.CartesianMotion I p v) ∧
    (IsoStart.five (hull m r) ↔ test m r) ∧
    ∀ {I p v s},m.CartesianMotion I p v → s∈I → (p s,v s)=r →
      let A:=arc I p v
      ((cartEquations A).height=(positionEquations A).height+5 ↔ test m r) ∧
      (test m r → oneFreeRate A ∧ ¬algebraicRates A) := by
  obtain ⟨I,p,v,j,d,e,c⟩:=m.local_existence a
  have b : r∈m.shell (m.energy r.1 r.2) (m.angular r.1 r.2):=⟨a,rfl,rfl⟩
  refine ⟨⟨I,p,v,j,Prod.ext d e,c⟩,classify b,?_⟩
  rintro _ _ _ _ w i rfl
  exact ⟨exact_arc w i,consequences w i⟩

end
end Three.PhaseStart
