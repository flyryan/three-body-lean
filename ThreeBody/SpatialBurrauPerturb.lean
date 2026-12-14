module

public import ThreeBody.SpatialBurrauReverse
public import ThreeBody.SpatialFamilyStart

/-! # Independent errors in all eighteen coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

open Newton.Family

lemma noise_small : (Newton.Burrau.noise : ℝ) ≤ 1/65536 := by
  unfold Newton.Burrau.noise
  push_cast
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num : (65536:ℝ) ≤ 2^16)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : (16:ℕ) ≤ 1300)))

/-- Each Cartesian position and velocity coordinate can be perturbed
independently. The masses and gravity stay fixed. -/
structure Nearby (r : ℝ) (Q V : Triple3) : Prop where
  size : r ≤ 1/65536
  position : Box9 r Q initial
  velocity : Box9 r V 0

lemma Nearby.neg (h : Nearby r Q V) : Nearby r Q (-V) := by
  refine ⟨h.size,h.position,fun i => ?_⟩
  simpa using h.velocity i

lemma Nearby.base (h : 0 ≤ r) (hu : r ≤ 1/65536) : Nearby r initial 0 :=
  ⟨hu,Box9.refl h _,Box9.refl h _⟩

lemma Nearby.ordinary (h : Nearby r Q V) : Sundman.ordinary Q :=
  (h.position.clear h.size).ordinary (by norm_num)

def starting (ε : ℚ) : Newton.Box :=
  startBox (Enclosures.TestFlight.problem 0) (2*ε) (2*ε)

lemma Nearby.at_launch {ε : ℚ} (h : Nearby (ε:ℝ) Q V) (H : MaximalFlight masses Q V D f) :
    Newton.At (starting ε) D f := by
  refine at_start (p:=Enclosures.TestFlight.problem 0)
    (x:=2*ε) (v:=2*ε) h.ordinary H ?_ ?_
  · rw [Enclosures.TestFlight.positions]
    simpa using h.position.norm
  rw [Enclosures.TestFlight.speeds,Rat.cast_zero,at_rest]
  simpa using h.velocity.norm

lemma component_bounds {P X : Triple3} (hr : r ≤ 1/65536) (h : Box9 r P X) :
    ‖P.1-X.1‖ ≤ 1/1000 ∧ ‖P.2.1-X.2.1‖ ≤ 1/1000 ∧ ‖P.2.2-X.2.2‖ ≤ 1/1000 := by
  have hq : 2*r ≤ 1/1000 := by linarith only [hr]
  exact ⟨(Newton.Family.radius (fun i => (h i).1)).trans hq,
    (Newton.Family.radius (fun i => (h i).2.1)).trans hq,
    (Newton.Family.radius (fun i => (h i).2.2)).trans hq⟩

lemma extended_side {x₀ y₀ : E} (hx : ‖x-x₀‖ ≤ 1/1000) (hy : ‖y-y₀‖ ≤ 1/1000) :
    ‖x-y‖ ≤ ‖x₀-y₀‖ + 1/100 := by
  have h := norm_sub_le_norm_sub_add_norm_sub x x₀ y
  have h' := norm_sub_le_norm_sub_add_norm_sub x₀ y₀ y
  rw [norm_sub_rev y₀ y] at h'
  linarith

end Burrau

end ThreeBody.Space
