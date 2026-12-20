import FastFlowWindow

/-! Projected polynomial derivatives and visibility give the planar window. -/
namespace Three.FastFlow
noncomputable section
open Filter Topology Set PoleClock FastTurn PoleChart RealPhase FastSlide

open PoleFlat

def planar (p : Site) {l : V ℝ} (o : PlaneGap.compatible l p.L) :
    Window p.m (PlaneGap.slice p.m p.h p.L l) where
  A := (PoleFlat.cut (p:=p) o).field
  read := p.phase ∘ pass (shift l)
  legal := fun w => p.Legal (pass (shift l) w)
  good := by
    intro x h
    have t : Tendsto (pass (shift l)) (𝓝 ((0:ℝ),x)) (𝓝 ((0:ℝ),shift l x)) :=
      (pass (shift l)).continuous.continuousAt
    exact t.eventually (Site.near (p:=p) h)
  nearby := fun w h => ((pass (shift l)).continuous.continuousAt (x:=w)).eventually (Site.legal_open h)
  member := fun w k => ⟨p.hit _,(image o.1 w.2).inside (w:=pass (shift l) w) o.2 k,p.relative _⟩
  tracks := fun f => flat p f o
  power := by
    intro f
    obtain ⟨d,F,h,t⟩ := p.reduces f
    exact ⟨d,F ∘ pass (shift l),reflect (shift l) h,fun _ j => t _ j⟩
  short := by
    intro c ε j k
    refine ⟨(shift l) ⁻¹' (FastLap.tight p c ε).O,
      (FastLap.tight p c ε).isOpen.preimage (shift l).continuous,?_,?_,?_⟩
    · exact preimage_mono (f:=shift l) FastLap.shrink
    · exact fun _ h => FastLap.planar o j k h
    · exact fun _ _ _ => FastLap.slice (p:=p) o

end
end Three.FastFlow
