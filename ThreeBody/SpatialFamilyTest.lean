module

public import ThreeBody.SpatialFamilyLaw
public import ThreeBody.SpaceNewtonTightPhysical
public import ThreeBody.SpatialTimingResult

/-! # A uniform theorem for all twenty-two independent inputs -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

/-- A test case fixes a real box of input data, the reporting intervals
and the error targets. Its input is only the sequence of proposed steps. -/
structure Request where
  radius : ℚ
  stop : ℚ
  floor : ℚ
  tolerance : ℚ
  marks : List Report
  cuts : Fin (marks.length+1) → ℚ
  brackets : Fin marks.length → Surface.Ports

def checkBox (job : Request) (gs : List Panel) : Option Box :=
  if 0 < job.radius ∧ job.radius ≤ 1/65536 then
    Tight.accept gravityLaw (7*job.radius) (seed job.radius) job.stop job.floor
      job.tolerance job.tolerance job.marks job.cuts job.brackets gs
  else none

variable {job : Request} {gs : List Panel} {b : Box}

lemma ok (hc : checkBox job gs = some b) :
    0 < job.radius ∧ job.radius ≤ 1/65536 ∧
    Tight.accept gravityLaw (7*job.radius) (seed job.radius) job.stop job.floor
      job.tolerance job.tolerance job.marks job.cuts job.brackets gs = some b := by
  unfold checkBox at hc
  split at hc
  · next h => exact ⟨h.1,h.2,hc⟩
  contradiction

structure Outcome (job : Request) (b : Box) (M : Masses) (Q V : Triple3)
    (F : ℝ → Triple3) : Prop where
  flight : MaximalFlight M Q V univ F
  positions : Forecast univ F b job.stop job.floor job.tolerance job.tolerance
  timeline : ∃ a u d, Surface.Profile F 0 job.stop job.marks job.brackets a u d
  count : (Extended.Turns F 0 job.stop).ncard = job.marks.length
  visits : (Extended.CloseVisits F job.stop).ncard = job.marks.length
  contacts : (Surface.contacts F 0 job.stop).ncard = 2*job.marks.length
  events : (Surface.events F 0 job.stop).ncard = 3*job.marks.length

/-- The same output bounds hold simultaneously on an uncountable
closed box in the initial positions, velocities, gravity and masses. -/
theorem uniform (hc : checkBox job gs = some b)
    (h : Cube (job.radius:ℝ) M Q V) : ∃! F, Outcome job b M Q V F := by
  obtain ⟨_,hr,ht⟩ := ok hc
  obtain ⟨f,hf,hu⟩ := h.unique hr
  have hs := h.data.at_seed hr hf
  have hn := h.constants.near hr
  obtain ⟨hpos,⟨a,u,d,hp⟩,hm,he⟩ := Tight.physical reference hn hf hs ht
  exact ⟨f,⟨hf,hpos,⟨a,u,d,hp⟩,Extended.turns_card hp.toEnumeration,
    hp.toEpisodes.card,hm,he⟩,fun g hg => hu g hg.flight⟩

end Newton.Family

end ThreeBody.Space
