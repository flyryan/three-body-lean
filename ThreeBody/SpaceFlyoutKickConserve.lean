module

public import ThreeBody.SpaceFlyoutKickEnergy

/-! # The transverse speed of the departing body from exact angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

open RadialPhase (instant outside)
variable {R u F W j' : ℝ}
open Kick
namespace Chosen
variable (g : Chosen p k D f)
include g

theorem approach :
    Inclined.Approach mass (mass.energyOf initial (velocity p k)) 498 initial
      (velocity p k) D f := by
  refine ⟨g.run,rfl,g.tail.future,fun _ ht => g.never ht,
    fun _ ht => ⟨((g.physical ht).regular (g.never ht)).1,g.newton ht⟩,
    ⟨_,g.tail.pace,fun _ ht => (g.room ht).trans (g.tail.clear ht)⟩,?_,
    fun _ ht => g.negative ht,g.limit,?_,?_⟩
  · rw [initial_pair,base_norm,mul_one]
    exact fun _ ht => ⟨g.positive ht,g.tail.short _ ht⟩
  · obtain ⟨_,_,_,_,_,T,C,_,_,_,_,_,hh⟩ := g.asymptote
    refine ⟨C,hh.constant,?_⟩
    intro s
    obtain ⟨t,ht,hm⟩ := hh.later (b:=max T s)
    have hu := (le_max_left _ _).trans ht.le
    have h := hh.lower t hu hm
    exact ⟨t,(le_max_right _ _).trans_lt ht,h.1,g.positive (hh.start.le.trans hu),h.2.1⟩
  obtain ⟨l,θ,W,d,_,_,_,hl,h,_,_,he,_⟩ := g.asymptote
  rw [←central] at he
  have hp := g.fast
  exact ⟨l,θ,W,d,hl,h.speed,h.unit,by rw [real_inner_comm];linarith only [h.along,hp],
    by linarith only [h.across,hp],h.outer,he⟩

lemma exterior_area (ht : 0 ≤ t) :
    moment (jacobi mass f t) (deriv (jacobi mass f) t) =
    (3/4:ℝ) • (BoundedPair.turn f 0 - BoundedPair.turn f t) := by
  have hh := g.approach.fixed_total ht
  have hv := (Flyout.offset_deriv mass (g.newton ht).1).deriv
  have h₀ : moment ((500:ℝ) • axis) (p • axis) = 0 := by
    ext i;fin_cases i <;> simp [moment] <;> ring
  rw [Inclined.total,Inclined.total,initial_offset,velocity_offset,h₀,weight,
    show innerMass mass = 1/2 by norm_num [mass,innerMass],smul_zero,add_zero] at hh
  change deriv (jacobi mass f) t = _ at hv
  rw [hv,BoundedPair.turn,BoundedPair.turn,g.run.position,g.run.velocity.deriv]
  change moment (Flyout.offset mass (f t)) (Flyout.offset mass (deriv f t)) = _
  have ha := congrArg (fun x : E => (3/2:ℝ) • x) hh
  rw [show moment (Flyout.offset mass (f t)) (Flyout.offset mass (deriv f t)) =
    (3/2:ℝ) • ((1/2:ℝ) • spin (f t) (deriv f t) +
      (2/3:ℝ) • moment (Flyout.offset mass (f t)) (Flyout.offset mass (deriv f t))) -
      (3/4:ℝ) • spin (f t) (deriv f t) by module,ha]
  unfold spin
  module

lemma transverse (ht : 0 ≤ t) :
    ‖moment (jacobi mass f t) (deriv (jacobi mass f) t)‖ ≤ 1/125000 := by
  rw [g.exterior_area ht,norm_smul_of_nonneg (by norm_num)]
  linarith only [norm_sub_le (BoundedPair.turn f 0) (BoundedPair.turn f t),g.tiny_spin le_rfl,
    g.tiny_spin ht]

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
