module

public import ThreeBody.SpatialKeplerDecay

/-! # Rates for products and scalar multiples -/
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

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  {F G H : ℝ → X} {A : ℝ → Y} {l m : ℝ → ℝ} {u₀ : X}

lemma Decay.product (h : Decay n F) (k : Decay i A)
    {Z : Type} [NormedAddCommGroup Z] {B : ℝ → Z}
    (he : ∀ᶠ t in atTop, ‖B t‖ ≤ ‖F t‖*‖A t‖) :
    Decay (n+i) B := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [h,k,he] with t ht kt et
  rw [pow_add,← div_mul_div_comm]
  exact et.trans (mul_le_mul ht kt (norm_nonneg _) ((norm_nonneg _).trans ht))

lemma Decay.mul (h : Decay n l) (k : Decay i m) :
    Decay (n+i) (fun t => l t * m t) :=
  h.product k (Eventually.of_forall (fun _ => (norm_mul _ _).le))

lemma Decay.smul [NormedSpace ℝ X] (h : Decay n l) (k : Decay i F) :
    Decay (n+i) (fun t => l t • F t) :=
  h.product k (Eventually.of_forall (fun _ => (norm_smul _ _).le))

lemma Decay.inner [InnerProductSpace ℝ X] (h : Decay n F) (k : Decay i G) :
    Decay (n+i) (fun t => ⟪F t,G t⟫) :=
  h.product k (Eventually.of_forall (fun _ => norm_inner_le_norm _ _))

lemma Decay.const_mul (h : Decay n l) (b : ℝ) : Decay n (fun t => b*l t) := by
  simpa only [Nat.zero_add] using (fixed b).mul h

lemma Decay.const_smul [NormedSpace ℝ X] (h : Decay n F) (b : ℝ) :
    Decay n (fun t => b • F t) := by
  simpa only [Nat.zero_add] using (fixed b).smul h

lemma Decay.norm (h : Decay n F) : Decay n (fun t => ‖F t‖) :=
  h.dom (Eventually.of_forall (fun _ => (Real.norm_of_nonneg (norm_nonneg _)).le))

lemma Decay.div_const (h : Decay n l) (b : ℝ) : Decay n (fun t => l t / b) := by
  simpa only [div_eq_mul_inv,Nat.add_zero] using h.mul (fixed b⁻¹)

lemma Decay.pow (h : Decay 0 l) (n : ℕ) : Decay 0 (fun t => (l t)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using fixed (1:ℝ)
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma reciprocal (ha : 0 < a) (h : ∀ᶠ t in atTop, a ≤ l t) :
    Decay 0 (fun t => (l t)⁻¹) := by
  apply limited (b:=a⁻¹)
  filter_upwards [h] with t ht
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (ha.le.trans ht))]
  simpa only [one_div] using one_div_le_one_div_of_le ha ht

lemma Decay.div (h : Decay n l) (ha : 0 < a) (k : ∀ᶠ t in atTop, a ≤ m t) :
    Decay n (fun t => l t / m t) := by
  simpa only [div_eq_mul_inv,Nat.add_zero] using h.mul (reciprocal ha k)

lemma Decay.tendsto_bound (h : Tendsto F atTop (𝓝 u₀)) : Decay 0 F := by
  apply limited (b:=‖u₀‖+1)
  exact (h.norm.eventually (gt_mem_nhds (lt_add_one _))).mono (fun _ he => he.le)

end Tidal.Scattering

end ThreeBody.Space
