module

public import ThreeBody.SpatialSevenData
public import ThreeBody.SpaceNewtonTightNearby

/-! # An endpoint test for permanent escape at masses three, four and five -/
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

/-- Relative vectors for the possible escaping body A and inner pair B,C. -/
def pair (P : Triple3) : E := P.2.2-P.2.1
def away (P : Triple3) : E := P.1-(1/9:ℝ) • ((4:ℝ) • P.2.1+(5:ℝ) • P.2.2)

def det (B C : E) : ℝ := B 0*C 1-B 1*C 0

/-- One component suffices. A planar motion is not required. -/
def turn (P Z : Triple3) : ℝ := det (pair P) (pair Z)

/-- A sufficient condition at one ordinary time. -/
structure Departing (P Z : Triple3) : Prop where
  close : ‖pair P‖ < 2
  far : 32 ≤ ‖away P‖
  speed : 2*‖away P‖ ≤ ⟪away P,away Z⟫
  rotation : 1/4 ≤ |turn P Z|

/-- Closed bounds to continue by induction. The second argument is elapsed time. -/
structure Corridor (P : Triple3) (s : ℝ) : Prop where
  lower : 1/648 ≤ ‖pair P‖
  upper : ‖pair P‖ ≤ 2
  distance : 30+s ≤ ‖away P‖

lemma third (P : Triple3) (hp : ‖pair P‖ ≤ 2) :
    ‖away P‖-2 ≤ ‖P.2.1-P.1‖ ∧ ‖away P‖-2 ≤ ‖P.2.2-P.1‖ := by
  constructor
  · have he : away P = P.1-P.2.1 + (-5/9:ℝ) • pair P := by unfold away pair; module
    have h := norm_add_le (P.1-P.2.1) ((-5/9:ℝ) • pair P)
    rw [←he,norm_smul,Real.norm_eq_abs,abs_of_neg (by norm_num : (-5/9:ℝ)<0),
      norm_sub_rev P.1] at h
    linarith
  have he : away P = P.1-P.2.2 + (4/9:ℝ) • pair P := by unfold away pair; module
  have h := norm_add_le (P.1-P.2.2) ((4/9:ℝ) • pair P)
  rw [←he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4/9),
    norm_sub_rev P.1] at h
  linarith

lemma Corridor.bounds (h : Corridor P s) :
    28+s ≤ ‖P.2.1-P.1‖ ∧ 28+s ≤ ‖P.2.2-P.1‖ := by
  have hd := h.distance
  obtain ⟨a,b⟩ := third P h.upper
  constructor <;> linarith

lemma Corridor.apart (h : Corridor P s) (hs : 0 ≤ s) : Newton.Apart P (1/648) := by
  obtain ⟨a,b⟩ := h.bounds
  exact ⟨by linarith,h.lower,by linarith⟩

lemma Corridor.regular (h : Corridor P s) (hs : 0 ≤ s) : Sundman.ordinary P :=
  (h.apart hs).ordinary (by norm_num)

lemma energy : masses.energyOf initial (0:Triple3) = -769/60 := by
  obtain ⟨a,b,c⟩ := Horizon.initial_sides
  unfold Masses.energyOf Masses.spread Masses.relative Masses.binding
  rw [a,b,c]
  norm_num [masses]

end Burrau

end ThreeBody.Space
