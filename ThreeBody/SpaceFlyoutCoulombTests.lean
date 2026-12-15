module

public import ThreeBody.SpaceFlyoutCoulombRigidity

/-! # Two scalar orders sufficient for the terminal contraction -/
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

def signal (t : ℝ) := (g.u t)⁻¹ * projection M (f t)

def loadDiff (t : ℝ) := weightC (f t) (g.u t)-weightB (f t) (g.u t)

lemma Frame.torque_test
    (h : (fun t => signal g t • lever g t) =O[atTop]
      (fun t => defect g π₀ t*lengthAt f t)) :
    TorqueControl g π₀ := by
  apply bound_epoch M g.W
  have hh := bound_shrink h ((bounded_tendsto g.factor_limit).const_mul_left (2*M.G*M.m₁))
  refine hh.congr' ?_ EventuallyEq.rfl
  filter_upwards [g.top.eventually (eventually_gt_atTop (0:ℝ)),g.late] with t hu ht
  rw [impulse,← show g.u t = epoch M g.W t from rfl,torque_scaled M hu (g.separation_pos ht),
    smul_smul]
  rfl

lemma Frame.exterior_test
    (h : (fun t => loadDiff g t • π₀ (pair (f t))) =O[atTop] (defect g π₀)) :
    ExteriorControl g π₀ := by
  apply bound_epoch M g.W
  have hh := (bound_shrink (g.y_control π₀) (bounded_tendsto g.weights.1)).neg_left
  have hi := hh.add (h.const_smul_left (left M*right M))
  refine (hi.const_smul_left (M.G*M.total)).congr' ?_ EventuallyEq.rfl
  filter_upwards [g.top.eventually (eventually_gt_atTop (0:ℝ))] with t hu
  rw [←map_smul,force,← show g.u t = epoch M g.W t from rfl,force_scaled M _ hu,
    map_smul,map_add,map_neg,map_smul,map_smul,←smul_smul (left M*right M)]
  rfl

lemma Frame.signal_length : signal g =O[atTop] lengthAt f := by
  have hh := bound_inner (bounded_tendsto g.travels) (inner_norm f)
  have hx := (g.reciprocal.mul (bounded_decay g.distances)).mul
    (isBigO_refl (lengthAt f) atTop)
  simp only [one_mul] at hh hx
  have hh' := hh.add (hx.const_mul_left (bias M))
  refine hh'.congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  rw [real_inner_smul_left,signal,projection]
  change _ = _ * (⟪jacobi M f t,pair (f t)⟫+bias M*lengthAt f t^2)
  ring

lemma Frame.lever_length : lever g =O[atTop] lengthAt f := by
  have hh := bound_moment (inner_norm f) (bounded_tendsto g.travels)
  simpa only [mul_one] using! hh

lemma Frame.load_test (h : signal g =O[atTop] (defect g π₀)) :
    loadDiff g =O[atTop] (defect g π₀) := by
  have hh := (g.reciprocal.mul (bounded_tendsto g.factor_limit)).mul h
  simp only [one_mul] at hh
  refine (hh.const_mul_left 2).congr' ?_ EventuallyEq.rfl
  filter_upwards [g.top.eventually (eventually_gt_atTop (0:ℝ)),g.late] with t hu ht
  rw [signal,loadDiff,load M hu (g.separation_pos ht)]
  ring

end Tidal.LongRange

end ThreeBody.Space
