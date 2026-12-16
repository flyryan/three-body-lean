module

public import ThreeBody.SpaceFlyoutCoulombOrbitLenz

/-! # An orthonormal moving frame with continuous values through inner collisions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
open Scattering (axisU axisV eccS eccC Frame BoundState driftK driftC driftS driftQ driftD)
def first (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  lenz M f t - (2*instant M e f t/gm M) • rel f t

def second (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  (localScale M e f t / gm M) • (lengthAt f t • velPair f t)

def rise (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  localScale M e f t * pairing f t / gm M

def fall (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  1 - localScale M e f t^2 * lengthAt f t / gm M

namespace Safe
variable (z₀ : Safe M e f t)
include z₀

lemma first_eq (ho : Sundman.ordinary (f t)) :
    first M e f t = axisU (gm M) (rel f t) (velPair f t) := by
  rw [first,RadialPhase.lenz_regular M ho,RadialPhase.instant_eq z₀.law ho,
    RadialPhase.vector,specific,rel,velPair,axisU]
  have he : ‖pair (deriv f t)‖ ^ 2 / gm M - 1 / ‖pair (f t)‖ -
      2 * (‖pair (deriv f t)‖ ^ 2 / 2 - gm M / ‖pair (f t)‖) / gm M = 1/‖pair (f t)‖ := by
    have hk := gm_pos M
    have hx := (z₀.state ho).pos
    unfold rel at hx
    field_simp
    ring
  rw [sub_right_comm,←sub_smul,he]

lemma second_eq (ho : Sundman.ordinary (f t)) :
    second M e f t = axisV (gm M) (rel f t) (velPair f t) := by
  rw [second,localScale_eq z₀.law ho,axisV,smul_smul,div_mul_eq_mul_div]
  rfl

lemma rise_eq (ho : Sundman.ordinary (f t)) :
    rise M e f t = eccS (gm M) (rel f t) (velPair f t) := by
  rw [rise,localScale_eq z₀.law ho]
  rfl

lemma fall_eq (ho : Sundman.ordinary (f t)) :
    fall M e f t = eccC (gm M) (rel f t) (velPair f t) := by
  rw [fall,localScale_eq z₀.law ho]
  rfl

theorem frame :
    Scattering.Frame (first M e f t) (second M e f t) (rise M e f t) (fall M e f t) := by
  by_cases ho : Sundman.ordinary (f t)
  · rw [z₀.first_eq ho,z₀.second_eq ho,z₀.rise_eq ho,z₀.fall_eq ho]
    exact (z₀.state ho).frame
  have hz := z₀.contact ho
  have hm : pair (f t) = 0 := norm_eq_zero.mp hz
  obtain ⟨_,a,ha,hv⟩ := z₀.law.second (sub_eq_zero.mp hm).symm
  have h : Tendsto (fun u => unitEdge (pair (f u))) (𝓝[≠] t) (𝓝 a) := hv
  rw [first,second,rise,fall,rel,RadialPhase.lenz,ite_eq_left hm,h.limUnder_eq,
    RadialPhase.pairing_zero hz,hz,hm]
  constructor <;> simp [ha]

end Safe

lemma Regular.continuous (j : Regular M e D f t) :
    ContinuousAt (first M e f) t ∧ ContinuousAt (second M e f) t ∧
    ContinuousAt (rise M e f) t ∧ ContinuousAt (fall M e f) t :=
  ⟨j.lenz_cont.sub (((continuousAt_const.mul j.energy).div_const _).smul j.position),
    (j.local_scale.div_const _).smul j.velocity,(j.local_scale.mul j.radial).div_const _,
    continuousAt_const.sub (((j.local_scale.pow 2).mul j.distance).div_const _)⟩

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
