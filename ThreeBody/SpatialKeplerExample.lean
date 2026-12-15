module

public import ThreeBody.SpaceFlyoutRational

/-! # Direct kernel evaluation of the first escape test and search stage -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

open Enclosures

/-- Rational inputs common to the launch proof and the boundary example. -/
def initialCase (y v u : ℚ) : Problem :=
  ⟨1,1,1,1,(![0,y,0],![-1/2,0,0],![1/2,0,0]),
    (![0,v,0],![0,0,-u/2],![0,0,u/2])⟩

/-- Direct success requires no disk evaluation. It certifies absence of
future collisions from the launch itself. -/
theorem launch_sound {p : Problem} {n : ℕ} (h : Detect.launch p n = true) :
    ∃ hp : p.Valid, ∀ D f, p.Flight hp D f →
      ∃ b : Bounds (p.system hp).physical, b.Future f D 0 := by
  unfold Detect.launch at h
  split at h
  next hp =>
    refine ⟨hp,fun D f H => ?_⟩
    have he := Detect.snapshot_sound h
    have hh := p.as_input hp H
    rw [← hh.position,← hh.velocity.deriv] at he
    exact he.future hh.flight.origin hh
  contradiction

theorem launch_iff {p : Problem} (hp : p.Valid) :
    (∃ n, Detect.launch p n = true) ↔
      Detection.Test (p.system hp).physical (Search.realize p.X) (Search.realize p.V) := by
  simp only [Detect.launch,dite_eq_left hp,Detect.snapshot_iff,fromTrio_ok]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem immediate : Detect.launch (initialCase 9 5 1) 32 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem first_stage : Detect.step (initialCase 9 5 1) 0 = true := by decide +kernel

theorem first_flight :
    let p := initialCase 9 5 1
    ∃ hp : p.Valid, ∃ D f, p.Flight hp D f ∧
      (∃ b : Bounds (p.system hp).physical, b.Future f D 0) ∧
      Detection.Hyperbolic (p.system hp).physical D f := by
  obtain ⟨hp,h⟩ := launch_sound immediate
  obtain ⟨D,f,H⟩ := (initialCase 9 5 1).flight hp
  obtain ⟨b,hb⟩ := h D f H
  exact ⟨hp,D,f,H,⟨b,hb⟩,Detection.future_hyperbolic hb⟩

end Tidal.Scattering

end ThreeBody.Space
