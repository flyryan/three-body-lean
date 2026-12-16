module

public import ThreeBody.SpaceFlyoutCoulombOrbitPosition

/-! # Fixed-phase position and velocity estimates for every regular limit -/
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
open Scattering (side turn_inverse side_inverse turn_cancel side_cancel)
local notation "roll" => Scattering.turn

def OrbitFit (M : Masses) (e : ℝ) (W : E) (f : ℝ → Triple3)
    (o : Scattering.Ellipse) : Prop :=
  Tracks 1 (rel f) (o.position (gm M) (scale M e W)) ∧
  Tracks 1 (velPair f) (o.velocity (gm M) (scale M e W))

def lid (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) := 1 - fall M e f t

lemma Safe.recover_velocity (j : Safe M e f t) (hp : 0 < lid M e f t) :
    velPair f t = localScale M e f t • ((lid M e f t)⁻¹ • second M e f t) := by
  by_cases ho : Sundman.ordinary (f t)
  · rw [lid,j.second_eq ho,j.fall_eq ho,localScale_eq j.law ho]
    exact (j.state ho).recover.2.symm
  simp [lid,fall,j.contact ho] at hp

namespace Aligned
variable (j : Aligned M e D f W A B k l)
include j


lemma reconstruct {φ : ℝ → ℝ} (h : Tracks 1 (angle M e f W) φ)
    (hδ : 0 < δ) (hr : ∀ t, δ ≤ 1-side k l (φ t)) :
    Tracks 1 (velPair f) (fun t => scale M e W •
      ((1-side k l (φ t))⁻¹ • side A B (φ t))) := by
  have hv := j.vectors.second.trans (h.side A B)
  have hb : Tracks 1 (lid M e f) (fun t => 1-side k l (φ t)) :=
    (Tracks.refl 1 (fun _ => (1:ℝ))).sub (j.scalars.second.trans (h.side k l))
  have he : ∀ᶠ t in atTop, δ/2 ≤ lid M e f t := by
    filter_upwards [(hb.symm.error.limit (by decide)).eventually
      (gt_mem_nhds (div_pos hδ two_pos))] with t ht
    linarith only [hr t,ht]
  have hu := hb.reciprocal (by decide) hδ (Eventually.of_forall hr)
  have hw := hu.smul hv (Scattering.reciprocal (div_pos hδ two_pos) he)
    (hv.bound_right j.second_bound)
  have hs := j.scale_tracks.weaken (show 1 ≤ 2 by decide)
  have hl := (Scattering.reciprocal hδ (Eventually.of_forall hr)).smul
    (hv.bound_right j.second_bound)
  refine (hs.smul hw j.scale_bound hl).congr ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [j.safe,he] with t ht ha
  exact (ht.recover_velocity ((div_pos hδ two_pos).trans_le ha)).symm

theorem elliptic (h : k^2+l^2 < 1) :
    OrbitFit M e W f ⟨A,B,k,l,j.frame,h⟩ := by
  let o : Scattering.Ellipse := ⟨A,B,k,l,j.frame,h⟩
  have hp : Tracks 1 (angle M e f W) (o.angle (rate M e W)) := by
    apply (j.angle_residue.div_const o.lower).dom
    filter_upwards with t
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos o.floor_pos]
    have hh := o.inverse_bound (angle M e f W t) (o.angle (rate M e W) t)
    unfold Scattering.Ellipse.angle at hh
    rw [o.solved] at hh
    exact hh
  exact ⟨j.displacement hp,j.reconstruct hp o.floor_pos (fun t => o.below _)⟩

end Aligned

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
