module

public import ThreeBody.SpatialTidalTerminal

/-! # An equal-mass family with independent spin and radial motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

namespace Example
open Seven (vector)

def equal : Masses := ⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- Inner separation one and distance R from the center of the pair. -/
def sites (R : ℝ) : Triple3 := (vector R 0 0,vector (-1/2) 0 0,vector (1/2) 0 0)

/-- The pair turns in the plane of the first and third coordinates. -/
def velocities (s : ℝ) : Triple3 :=
  (vector 5 0 0,vector 0 0 (-s/2),vector 0 0 (s/2))

lemma position (R : ℝ) :
    pair (sites R) = vector 1 0 0 ∧ Flyout.offset equal (sites R) = vector R 0 0 := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [sites,pair,Flyout.offset,Flyout.right,equal,vector]

lemma velocity (s : ℝ) :
    pair (velocities s) = vector 0 0 s ∧ Flyout.offset equal (velocities s) = vector 5 0 0 := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [velocities,pair,Flyout.offset,Flyout.right,equal,vector] <;> ring

lemma sizes (R : ℝ) (hR : 0 < R) :
    ‖pair (sites R)‖ = 1 ∧ ‖Flyout.offset equal (sites R)‖ = R := by
  rw [(position R).1,(position R).2]
  constructor <;> apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <;>
    norm_num [norm3,vector]

lemma speed_eq (s : ℝ) (hR : 0 < r) :
    Flyout.speed equal (sites r) (velocities s) = 5 := by
  rw [Flyout.speed,Early.outward,(sizes r hR).2,(position r).2,(velocity s).2]
  norm_num [dot3,vector]
  field_simp

lemma specific_eq (s : ℝ) (hR : 0 < r) :
    specific equal (sites r) (velocities s) = s^2/2-2 := by
  rw [specific,(sizes r hR).1,(velocity s).1]
  norm_num [norm3,vector,gm,equal]

lemma spin_eq (R : ℝ) (hs : 0 ≤ s) :
    ‖spin (sites R) (velocities s)‖ = s := by
  rw [spin,(position R).1,(velocity s).1]
  apply (sq_eq_sq₀ (norm_nonneg _) hs).mp
  norm_num [norm3,moment,vector]

lemma flat (R s : ℝ) : Burrau.turn (sites R) (velocities s) = 0 := by
  rw [Burrau.turn,(position R).1,(velocity s).1]
  norm_num [det,vector]

end Example

end Tidal

end ThreeBody.Space
