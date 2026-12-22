import PhaseStartFamily

/-! A finite list of geometric and force checks at a single ordinary state. -/
namespace Three.PhaseStart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


open scoped Classical

def matched (m : Data) (r : Snapshot) :=
  ∃ t,twin m t=Jacobi.opposite m (Axial.right t) ∧ IsoJets.orthogonal t r

def test (m : Data) (r : Snapshot) :=
  ¬LineLaunch.test m r ∧ (AlongLine r ∨ matched m r ∧ ¬IsoEqual.test r)

theorem aligned (a : m.Valid r) :
    Straight (hull m r) ↔ LineLaunch.test m r ∨ AlongLine r := by
  obtain ⟨I,p,v,j,d,e,c⟩:=m.local_existence a
  have h : (p 0,v 0)=r:=Prod.ext d e
  rw [←h,←LineAll.collinear c j]
  exact ⟨fun u t i=>u _ (contains_arc c j (holds i)),straight_hull c j⟩

theorem paired (a : m.Valid r) :
    PhaseCount.Repeated (hull m r) ↔ IsoEqual.test r ∨ matched m r := by
  constructor
  · rintro ⟨t,h⟩
    exact ((IsoCartesian.hull_iff a).mp h).imp_right (fun b=>⟨t,b⟩)
  rintro (h|⟨t,h⟩)
  · exact ⟨.x,(IsoCartesian.hull_iff a).mpr (.inl h)⟩
  exact ⟨t,(IsoCartesian.hull_iff a).mpr (.inr h)⟩

end
end Three.PhaseStart
