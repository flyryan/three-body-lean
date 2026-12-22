import CycleHeightFinal

/-! The exceptional branch is determined at any single date. -/
namespace Three.CycleOutcome
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid CycleTips
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


def unequal (q : Triple) : Prop :=
  ∀ t,RealPhase.dist q.pair (Axial.left t)≠RealPhase.dist q.pair (Axial.right t)

def scalene (I : Set ℝ) (p : ℝ → Triple) : Prop := ∃ t∈I,unequal (p t)

lemma exists_iff : scalene I p ↔ ¬IsoCartesian.detected (Trace.arc I p w) := by
  constructor
  · rintro ⟨t,k,e⟩ h
    obtain ⟨u,y⟩ := h (p t,w t) (Trace.holds k)
    exact e u y
  intro h
  unfold IsoCartesian.detected at h
  push Not at h
  obtain ⟨_,⟨t,k,rfl⟩,z⟩:=h
  exact ⟨t,k,z⟩

variable (c : m.CartesianMotion I p w) (i : s∈I)
include c i

theorem launch : scalene I p ↔ ¬∃ t,IsoCartesian.test m t (p s,w s) :=
  (exists_iff (w:=w)).trans (not_congr (IsoCartesian.arc_iff c i))

variable (j : ∀ᶠ t in atTop,t∈I) (a : CycleTips.ordinary b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ)
include j a l k

theorem criterion : exactOn m (p s,w s) E ℓ ↔ scalene I p :=
  (CycleHeight.criterion c i j a l k).trans (launch c i).symm

theorem classify (f : scalene I p) :
    (ℓ≠0 ∧ (∀ t∈I,outside (p t,w t)) ∧
      ExitLaw.detects (m:=m) (I:=I) (p:=p) (u₁:=w) (p s,w s) (m.shell E ℓ) 4) ∨
    (∃ n : V ℝ,n≠0 ∧ (∀ t∈I,inPlane n (p t,w t)) ∧
      ExitLaw.detects (m:=m) (I:=I) (p:=p) (u₁:=w) (p s,w s) (slice m E ℓ n) 6) :=
  OpenLaw.classify c i k ((criterion c i j a l k).mpr f)

end
end Three.CycleOutcome
