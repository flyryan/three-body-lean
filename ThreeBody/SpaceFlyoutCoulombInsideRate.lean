module

public import ThreeBody.SpaceFlyoutCoulombOutsideLimit

/-! # Inner size is continuously differentiable even at a close pair contact -/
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

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
open Detection (rho innerRadius outerRadius positive_gravity)
open BoundedPair (binding binding_pos)
variable {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {W' : E}

def insideD (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  2*dilationAt M f t - outerD M f t

lemma dilation_rate (H : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (dilationAt M f) (2*e+M.binding (f t)) t := by
  obtain ⟨z,B₀⟩ := H.follows
  have hc := follower_clear B₀ ht ho
  have hx := (Horizon.radial_rate B₀.run hc).comp t
    (B₀.run.inverse_deriv (B₀.lives ht) hc)
  rw [mul_inv_cancel_right₀ ((tick_pos _ _ _).mpr hc).ne'] at hx
  have hk : M.spread (deriv f t) = 2*e+2*M.binding (f t) := by
    have he := ((H.laws _ ht).regular ho).1
    unfold Masses.energyOf at he
    linarith only [he]
  have he : M.spread (vel M (z (ThreeBody.Space.inverse M e z t))) = 2*e+2*M.binding (f t) := by
    change M.spread (speed M e z t) = _
    rw [B₀.rate _ ht ho,change,←hk]
    simpa only [restore] using
      (shift_spread M (M.center (deriv f t)) (centered M (deriv f t))).symm
  rw [he,show (2*e+2*M.binding (f t))/2+e = 2*e+M.binding (f t) by ring] at hx
  exact hx.congr_of_eventuallyEq (eventually_of_mem (H.isOpen.mem_nhds ht)
    fun _ hu => follower_eq H B₀ hu)

lemma inside_first (H : Flight M e D f) (ht : t ∈ D) (hh : 0 < separation (f t)) :
    HasDerivAt (inside M f) (insideD M f t) t := by
  have eq : inside M f = fun t => inertiaAt M f t - outerSize M f t := by
    funext u
    rw [size_eq,add_sub_cancel_right]
  rw [eq]
  exact (dilated H ht).1.sub (exterior_first H ht hh)

namespace Apart
variable (j : Apart M e D f W)
include j

lemma local_rate : ∀ᶠ t in atTop, deriv (inside M f) =ᶠ[𝓝 t] insideD M f := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 j.live
  filter_upwards [eventually_gt_atTop T] with t ht
  filter_upwards [lt_mem_nhds ht] with u hu
  exact (inside_first j.flow (hT u hu.le).1 (hT u hu.le).2).deriv

lemma smooth : ∀ᶠ t in atTop, DifferentiableAt ℝ (inside M f) t ∧
    ContinuousAt (deriv (inside M f)) t := by
  filter_upwards [j.live,j.local_rate] with t ht he
  refine ⟨(inside_first j.flow ht.1 ht.2).differentiableAt,?_⟩
  have hc : ContinuousAt (insideD M f) t :=
    (continuousAt_const.mul (dilated j.flow ht.1).2).sub
      (exterior_second j.flow ht.1 ht.2).continuousAt
  exact hc.congr he.symm

lemma regular_pieces (t : ℝ) : Sundman.Pieces t (fun u => Sundman.ordinary (f u)) := by
  intro u hu
  have h := ((j.flow.laws _ (j.full hu.1)).isolated).filter_mono (nhdsGT_le_nhdsNE u)
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp h

end Apart

end Echo

end Tidal.LongRange

end ThreeBody.Space
