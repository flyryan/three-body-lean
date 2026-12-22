import PhaseSectorChoice

/-! The selected axis holds on the full algebraic family through a start. -/
namespace Three.PhaseSector
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool}


def turns (m : Data) (t : Edge) (r : Snapshot) :=
  m.angular r.1 r.2≠0 ∧ ¬LineLaunch.test m r ∧ ¬IsoEqual.test r ∧
  twin m t=Jacobi.opposite m (Axial.right t) ∧ IsoJets.orthogonal t r

lemma good (a : turns m t r) : PhaseStart.test m r :=
  ⟨a.2.1,.inr ⟨⟨t,a.2.2.2⟩,a.2.2.1⟩⟩

theorem family_choice (s : r∈m.shell h ℓ) (a : turns m t r) :
    Pattern m t (chosen t r) ℓ (hull m r) := by
  have l:ℓ≠0:=s.2.2 ▸ a.1
  have k:=(PhaseStart.classify s).mpr (good a)
  have e:=level s
  have p:=cart_prime s
  have u:=persistent m r
  have n:=PhaseHeights.active e p u l k
  have d:=IsoJets.matching s.1 a.2.2.2.1 a.2.2.2.2
  obtain ⟨_,j,f⟩:=SpinAxis.directions e p u n k d
  rw [index s l d.mass (f r (seed s.1)).1]
  exact ⟨d,f⟩

lemma locked (a : turns m t r) (s : m.Valid r) :
    SpinAxis.Fixed t (chosen t r) r ∧ Sector t (chosen t r) (m.angular r.1 r.2) r := by
  have h : r∈m.shell (m.energy r.1 r.2) (m.angular r.1 r.2):=⟨s,rfl,rfl⟩
  exact (family_choice h a).2 r (seed s)

end
end Three.PhaseSector
