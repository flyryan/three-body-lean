module

public import ThreeBody.SpaceFlyoutCoulombBoundedTools

/-! # Deviation from the limiting line and a projected exterior constraint -/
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

def defect (t : ℝ) := defectSum (BoundedPair.turn f)
  (fun t => lenz M f t+g.d) (fun t => π₀ (jacobi M f t)) t

def sideways (t : ℝ) := pair (f t)-lengthAt f t • g.d

lemma defect_pos (t : ℝ) : 0 ≤ defect g π₀ t := by
  unfold defect defectSum
  positivity

lemma Frame.spin_control : BoundedPair.turn f =O[atTop] (defect g π₀) := by
  apply IsBigO.of_norm_le
  intro t
  unfold defect defectSum
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

lemma Frame.lenz_control :
    (fun t => lenz M f t+g.d) =O[atTop] (defect g π₀) := by
  apply IsBigO.of_norm_le
  intro t
  unfold defect defectSum
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

lemma Frame.y_control :
    (fun t => π₀ (jacobi M f t)) =O[atTop] (defect g π₀) := by
  apply IsBigO.of_norm_le
  intro t
  unfold defect defectSum
  exact le_add_of_nonneg_left (by positivity)

lemma Frame.sideways_control : sideways g =O[atTop] (defect g π₀) := by
  have hs : (fun t => pair (f t)+lengthAt f t • lenz M f t) =O[atTop] (defect g π₀) := by
    have hv := ((bounded_decay g.pairs).mul (g.spin_control π₀).norm_left).const_mul_left
      (gm M)⁻¹
    simp only [one_mul] at hv
    apply IsBigO.of_norm_left
    refine hv.congr' ?_ EventuallyEq.rfl
    filter_upwards [g.late] with t ht
    rw [g.vector_dist ht]
    ring
  have hh := bound_shrink (g.lenz_control π₀) (bounded_decay g.distances)
  refine (hs.sub hh).congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  unfold sideways
  module

lemma inner_norm (f : ℝ → Triple3) :
    (fun t => pair (f t)) =O[atTop] lengthAt f :=
  IsBigO.of_norm_le (fun _ => le_rfl)

lemma Frame.reciprocal : (fun t => (g.u t)⁻¹) =O[atTop] (fun _ => (1:ℝ)) :=
  bounded_tendsto (tendsto_inv_atTop_zero.comp g.top)

end Tidal.LongRange

end ThreeBody.Space
