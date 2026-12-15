module

public import ThreeBody.SpaceFlyoutCoulombDeviation

/-! # Controlling the eccentricity equation at arbitrarily close periapses -/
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
open RadialPhase (lenz reaction response Leg Close instant)
open Scattering (Decay Tracks)
open Flyout (left right)
open Average (secant)
variable {l : Filter ℝ} {k : ℝ}

open Asymptotics
variable {p q m : ℝ → ℝ} {F H : ℝ → E}

variable (g : Frame M f) (π₀ : E →L[ℝ] E)

def impulse (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  moment (pair (f t)) (Bounds.field M (f t))

def TorqueControl :=
  (fun t : ℝ => t^3 • impulse M f t) =O[atTop] (fun t => defect g π₀ t * lengthAt f t)

variable {g : Frame M f} {π₀ : E →L[ℝ] E}

lemma TorqueControl.spin (h : TorqueControl g π₀) :
    (fun t : ℝ => t^3 • impulse M f t) =O[atTop] (defect g π₀) := by
  have he := (isBigO_refl (defect g π₀) atTop).mul (bounded_decay g.distances)
  simp only [mul_one] at he
  exact IsBigO.trans h he

lemma TorqueControl.vector (h : TorqueControl g π₀) :
    (fun t : ℝ => t^3 • response M f t) =O[atTop] (defect g π₀) := by
  have hl := bound_moment (bounded_decay (decay_scaled g.tide)) (g.spin_control π₀)
  simp only [one_mul] at hl
  have hh : (fun t : ℝ => moment (pair (deriv f t)) (t^3 • impulse M f t))
      =O[atTop] (defect g π₀) := by
    have he := bound_moment (isBigO_refl (fun t => pair (deriv f t)) atTop).norm_right
      (show _ =O[atTop] _ from h)
    apply he.trans
    have hp := (isBigO_refl (defect g π₀) atTop).mul (bounded_decay g.pairs)
    simp only [mul_one] at hp
    refine hp.congr' ?_ EventuallyEq.rfl
    filter_upwards with t
    ring
  refine ((hl.add hh).const_smul_left (gm M)⁻¹).congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  rw [Pi.smul_apply,response,reaction_split,smul_comm (t^3),smul_add (t^3),moment_scale,
    Average.area_right (pair (deriv f t))]
  rfl

lemma Frame.spin_small_defect (h : TorqueControl g π₀) :
    Controlled (defect g π₀) (BoundedPair.turn f) := by
  apply control_first (defect_pos g π₀) g.zero _ h.spin
  filter_upwards [Average.apart g.tail.outcome] with t ht
  exact BoundedPair.turn_rate g.law ht.1 ht.2

lemma Frame.lenz_small_defect (h : TorqueControl g π₀) :
    Controlled (defect g π₀) (fun t => lenz M f t+g.d) := by
  apply control_first (defect_pos g π₀) g.deviation _ h.vector
  filter_upwards [eventually_gt_atTop g.T] with t ht
  exact (g.vector_deriv ht).add_const _

end Tidal.LongRange

end ThreeBody.Space
