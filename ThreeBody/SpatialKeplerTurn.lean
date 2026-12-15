module

public import ThreeBody.SpatialKeplerDifference

/-! # Rotation of an ordered pair and the inverse rotation -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  {F G R₁ R₂ : ℝ → W₀} {θ ω ε : ℝ → ℝ} {A₀ B₀ : W₀}

/-- The instantaneous position and velocity directions after rotation. -/
def turn (A B : W₀) (t : ℝ) := cos t • A + sin t • B
def side (A B : W₀) (t : ℝ) := (-sin t) • A + cos t • B

lemma turn_side (A B : W₀) (t : ℝ) : side A B t = turn B (-A) t := by
  unfold side turn
  module

lemma turn_inverse (A B : W₀) (t : ℝ) :
    turn (turn A B (-t)) (side A B (-t)) t = A := by
  rw [turn,turn,side,cos_neg,sin_neg]
  calc
    _ = (sin t^2 + cos t^2) • A := by module
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]

lemma side_inverse (A B : W₀) (t : ℝ) :
    side (turn A B (-t)) (side A B (-t)) t = B := by
  rw [side,turn,side,cos_neg,sin_neg]
  calc
    _ = (sin t^2 + cos t^2) • B := by module
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]

lemma sin_bound (θ : ℝ → ℝ) : Decay 0 (fun t => sin (θ t)) := by
  apply limited (b:=1)
  exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _

lemma cos_bound (θ : ℝ → ℝ) : Decay 0 (fun t => cos (θ t)) := by
  apply limited (b:=1)
  exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _

lemma Decay.turn (h : Decay n F) (k : Decay n G) (θ : ℝ → ℝ) :
    Decay n (fun t => Scattering.turn (F t) (G t) (θ t)) := by
  simpa only [Scattering.turn,Nat.zero_add] using
    ((cos_bound θ).smul h).add ((sin_bound θ).smul k)

lemma Decay.side (h : Decay n F) (k : Decay n G) (θ : ℝ → ℝ) :
    Decay n (fun t => Scattering.side (F t) (G t) (θ t)) := by
  simpa only [Scattering.side,Nat.zero_add] using
    ((sin_bound θ).neg.smul h).add ((cos_bound θ).smul k)

lemma turn_rate (A B : W₀) (s : ℝ) :
    HasDerivAt (turn A B) (side A B s) s := by
  exact ((Real.hasDerivAt_cos s).smul_const A).add ((Real.hasDerivAt_sin s).smul_const B)

lemma side_rate (A B : W₀) (s : ℝ) :
    HasDerivAt (side A B) (-turn A B s) s := by
  convert! (((Real.hasDerivAt_sin s).neg).smul_const A).add
    ((Real.hasDerivAt_cos s).smul_const B) using 1
  unfold turn
  module

end Tidal.Scattering

end ThreeBody.Space
