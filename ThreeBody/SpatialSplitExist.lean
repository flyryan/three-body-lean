module

public import ThreeBody.SpatialSplitNumbers

/-! # A family of physical collisions with a changing angle -/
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
variable {r₀ : ℝ}

lemma H_small : 25*H/16 < B := by
  have hk : 0<K := by unfold K; positivity
  have hb : B-25*H/16=2*K^3/9 := by unfold B H; ring
  exact sub_pos.mp (hb.symm ▸ (by positivity : 0<2*K^3/9))

lemma H_zero : 0<H := by linarith only [H_pos]

theorem first_possible (r a : ℝ) (hu : u^2≤1/100) : Possible (first r u a) := by
  have hv := band hu
  refine ⟨by norm_num [first],L_pos,H_zero,?_,?_,?_,?_,?_,?_⟩
  · simp only [first,B]
    linarith
  · simp only [first,L₀,one_mul]
    rw [div_mul_cancel₀ _ H_zero.ne']
  · norm_num [first,B,W_sq]
  · norm_num [first]
  · simp only [first]
    linarith
  · simp only [first]
    linarith only [hu,hv]

theorem next_possible (r a : ℝ) (hu : u^2≤1/100) : Possible (next r u a) := by
  have hv := band hu
  have hh := H_zero
  refine ⟨by norm_num [next],L_pos,?_,H_small,?_,?_,?_,?_,?_⟩
  · unfold next; dsimp; positivity
  · simp only [next,L₀,one_mul]
    field_simp
    ring
  · have hb : B-25*H/16=2*K^3/9 := by unfold B H; ring
    have hc : (K^3)^2=(935/1168:ℝ)^3 := by rw [←pow_mul,mul_comm, pow_mul,K_sq]
    simp only [next,hb,div_pow,mul_pow,Z_sq,W_sq,hc]
    norm_num
  · simp only [next,Z_sq]
    norm_num
  · simp only [next]
    linarith
  · simp only [next,Z_sq]
    rw [show Z*(r+8*u/7)-r*Z=Z*(8*u/7) by ring,mul_pow,Z_sq]
    linarith only [hu,hv]

end TurningRay
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
