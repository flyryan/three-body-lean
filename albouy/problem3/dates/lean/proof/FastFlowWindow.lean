import FastFlowTrack

/-! The spatial chart tests every polynomial on the real energy and angular momentum level. -/
namespace Three.FastFlow
noncomputable section
open Filter Topology Set PoleClock FastTurn PoleChart RealPhase FastSlide


abbrev Core := PoleEllipse.State

/-- One open family displaying arbitrarily short limiting laps and detecting
all the polynomial relations of the prescribed physical set. -/
structure Window (m : Data) (S : Set Snapshot) where
  A : PoleClock.Field Core
  read : Space → RealPhase.State
  legal : Space → Prop
  good : ∀ x ∈ A.O, ∀ᶠ w in 𝓝 ((0:ℝ),x), 0 < w.1 → legal w
  nearby : ∀ w, legal w → ∀ᶠ v in 𝓝 w, legal v
  member : ∀ w, legal w → read w ∈ relative '' S
  tracks : ∀ f, Tracks A m read f
  power : ∀ f, ∃ (d : ℕ) (F : Space → ℝ), Ready A.O F ∧
    ∀ w, legal w → F w = w.1 ^ d * observe (read w) f
  short : ∀ (c ε : ℝ), c ≠ 0 → 0 < ε → ∃ U : Set Core, IsOpen U ∧ U ⊆ A.O ∧
    (∀ y ∈ U, ∃ r : Lap A.O A.K y, |r.shift c r.period| < ε) ∧
    ∀ (d : ℕ) (G : Space → ℝ) (g : Phase), Ready A.O G →
      (∀ w, legal w → G w = w.1 ^ d * observe (read w) g) →
      g ∉ equationsOf S → Visible U G

def spatial (p : Site) : Window p.m (p.m.shell p.h p.L) where
  A := p.field
  read := p.phase
  legal := p.Legal
  good := fun _ h => Site.near h
  nearby := fun _ h => Site.legal_open h
  member := fun w k => ⟨p.hit w,k.enter,p.relative w⟩
  tracks := raw p
  power := p.reduces
  short := by
    intro c ε j k
    refine ⟨(FastLap.tight p c ε).O,Site.isOpen _,FastLap.shrink,?_,?_⟩
    · intro z m
      obtain ⟨r,t,_⟩ := FastLap.patch j k m
      exact ⟨r,t⟩
    · exact fun _ _ _ => FastLap.space

end
end Three.FastFlow
