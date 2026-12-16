module

public import ThreeBody.SpatialLiftCount

/-! # Two directions that can first be distinguished at order 17 -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)

namespace TurningRay

/-- Two different angles, mass ratios and pair imbalances.
The radial speed, internal energy and a transverse component will vary. -/
def Z := √(7:ℝ)/5
def W₀ := √(32485:ℝ)/219
def K := √(68255:ℝ)/292
def H := 32*(1-K^3)/81
def B := H+2/9
def L₀ := B*(53/657)/H
def V₀ (u : ℝ) := 59085*H/28616-546217*W₀/2557920-16*u^2/7

def first (p u a : ℝ) : Data :=
  ⟨1,L₀,1/2,p,p/2+u,p^2+V₀ u,a,B,H,W₀,53/657⟩
def next (p u a : ℝ) : Data :=
  ⟨1,L₀,Z,p,Z*(p+8*u/7),p^2+V₀ u,a,B,25*H/16,5*Z*W₀/4,1325/10512⟩

lemma Z_sq : Z^2=7/25 := by
  rw [Z,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤7)]
  norm_num

lemma W_sq : W₀^2=32485/47961 := by
  rw [W₀,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤32485)]
  norm_num

lemma K_sq : K^2=935/1168 := by
  rw [K,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤68255)]
  norm_num

lemma H_pos : 1/9<H := by
  have hk : K < 179/200 := by nlinarith only [K_sq]
  rw [H,pow_succ K 2,K_sq]
  linarith

lemma L_pos : 0<L₀ := by
  have hh : 0<H := by linarith [H_pos]
  unfold L₀ B
  positivity

lemma band (hu : u^2≤1/100) : 1/40<V₀ u := by
  have hw : W₀ < 83/100 := by nlinarith only [W_sq]
  rw [V₀]
  linarith only [hu,hw,H_pos]

end TurningRay
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
