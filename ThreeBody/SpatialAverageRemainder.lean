module

public import ThreeBody.SpatialAverageTail

/-! # Removing the oscillation and the leading drift -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats radial profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

variable {J P : ℝ → E}

def remainder (J P : ℝ → E) (U A : E) (t : ℝ) : E :=
  J t - U - (t^3)⁻¹ • P t + (t^2)⁻¹ • ((1/2:ℝ) • A)

lemma decay (hJ : Tendsto J atTop (𝓝 U)) (hb : ∃ K, ∀ t, ‖P t‖ ≤ K) (A : E) :
    Tendsto (remainder J P U A) atTop (𝓝 0) := by
  have hf : Tendsto (fun t : ℝ => (t^2)⁻¹ • ((1/2:ℝ) • A)) atTop (𝓝 0) :=
    vanish (n:=2) (P:=fun _ => (1/2:ℝ) • A) ⟨_,fun _ => le_rfl⟩ (by decide)
  have he := ((hJ.sub_const U).sub (vanish hb (n:=3) (by decide))).add hf
  simpa only [sub_self,sub_zero,add_zero] using! he

lemma cubic (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t^3)⁻¹) (-3/t^4) t := by
  convert! ((hasDerivAt_id' t).pow 3).inv (by dsimp;positivity) using 1
  norm_num
  field_simp

lemma square (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t^2)⁻¹) (-2/t^3) t := by
  convert! ((hasDerivAt_id' t).pow 2).inv (by dsimp;positivity) using 1
  norm_num
  field_simp

lemma rate (U : E) (ht : 0 < t) (hj : DifferentiableAt ℝ J t)
    (hp : HasDerivAt P (C-A) t) :
    HasDerivAt (remainder J P U A)
      (deriv J t - ((-3/t^4) • P t + (t^3)⁻¹ • (C-A)) +
        (-2/t^3) • ((1/2:ℝ) • A)) t := by
  rw [add_comm ((-3/t^4) • P t)]
  exact ((hj.hasDerivAt.sub_const U).sub ((cubic ht).smul hp)).add
    ((square ht).smul_const ((1/2:ℝ) • A))

lemma simplify_rate (ht : 0 < t) (x y C A : E) :
    t^3 • (x - ((-3/t^4) • y + (t^3)⁻¹ • (C-A)) + (-2/t^3) • ((1/2:ℝ) • A)) =
      t^3 • x - C + (3:ℝ) • (t⁻¹ • y) := by
  rw [smul_add,smul_sub,smul_add,smul_smul,smul_inv_smul₀ (pow_pos ht 3).ne',
    smul_smul,show t^3*(-3/t^4) = -3*t⁻¹ by field_simp,
    show t^3*(-2/t^3) = -2 by field_simp]
  module

end Tidal.Average

end ThreeBody.Space
