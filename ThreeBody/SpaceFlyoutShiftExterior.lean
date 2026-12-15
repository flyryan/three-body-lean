module

public import ThreeBody.SpaceFlyoutShiftInterior

/-! # The exterior angular balance away from collisions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
open Tilt Tilt.Kick RadialPhase
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
namespace Arc
variable (g : Arc p k D f)
include g

open Tidal.Shooting.Inclined
open Flyout (innerMass outerMass)

lemma conserved (ht : 0 ≤ t) (u w : E) :
    mass.angular (f t) (deriv f t) u w = mass.angular initial (Tilt.velocity p k) u w := by
  obtain ⟨F,hf⟩ := mass.exists_euler
  let J := fun s => mass.angular (f s) (deriv f s) u w
  have hj (s : ℝ) (hs : 0 ≤ s) : HasDerivAt J 0 s := by
    obtain ⟨hd,he⟩ := g.newton hs
    have hv := F.project_deriv hd
    have ha := F.project_deriv he
    rw [mass.project_accel hf] at ha
    have hn : ThreeBody.Dynamics F.frame 0 1 (massColumns F f (deriv f)) s := by
      refine ⟨Variational.safe_zero (Sundman.regular_columns F (g.never hs)),hv.fst,hv.snd,?_,?_⟩
      · rw [F.frame.matrix_zero]; exact ha.fst
      rw [F.frame.matrix_zero]; exact ha.snd
    exact (hn.angular u w).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => mass.angular_eq hf f (deriv f) u w _)
  have hi : J t = J 0 := by
    have hb := increase (p₀:=J) ht (fun s hs => ⟨0,hj _ hs.1,le_rfl⟩)
    have hc := increase (p₀:=fun s => -J s) ht
      (fun s hs => ⟨_,(hj _ hs.1).neg,by norm_num⟩)
    exact le_antisymm (neg_le_neg_iff.mp hc) hb
  simpa only [J,g.run.position,g.run.velocity.deriv] using hi

lemma fixed_total (ht : 0 ≤ t) :
    Inclined.total mass (f t) (deriv f t) = Inclined.total mass initial (Tilt.velocity p k) :=
  vector_eq (fun u w => by rw [←angular_vector,←angular_vector,g.conserved ht])

lemma exterior_area (ht : 0 ≤ t) :
    moment (jacobi mass f t) (deriv (jacobi mass f) t) =
    (3/4:ℝ) • (BoundedPair.turn f 0 - BoundedPair.turn f t) := by
  have hh := g.fixed_total ht
  have hv := (Flyout.offset_deriv mass (g.newton ht).1).deriv
  have h₀ : moment ((500:ℝ) • axis) (p • axis) = 0 := by
    ext i;fin_cases i <;> simp [moment] <;> ring
  rw [Inclined.total,Inclined.total,initial_offset,velocity_offset,h₀,
    show outerMass mass = 2/3 by norm_num [mass,outerMass,Masses.total],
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

lemma speed_bounds (ht : 0 ≤ t) :
    99/100*p ≤ radialSpeed mass f t ∧ radialSpeed mass f t ≤ 71/70*p := by
  refine ⟨g.out_lower ht,?_⟩
  have hv : radialSpeed mass f t ≤ ‖deriv (jacobi mass f) t‖ := by
    rw [radialSpeed,Early.outward,div_le_iff₀ (g.far ht),mul_comm]
    exact real_inner_le_norm _ _
  have hx := norm_sub_norm_le (deriv (jacobi mass f) t) (p • axis)
  rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le g.fast)] at hx
  have hu := (g.course ht).trans (show (1:ℝ)/(70*p) ≤ 1/70 by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith only [g.fast])
  linarith only [hv,hx,hu,g.fast]

end Arc

end Tidal.Shooting.Shift

end ThreeBody.Space
