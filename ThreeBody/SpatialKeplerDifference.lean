module

public import ThreeBody.SpatialKeplerIntegral

/-! # Propagation of a common order of error -/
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

lemma Tracks.add (h : Tracks n F G) {I : ℝ → X} (k : Tracks n H I) :
    Tracks n (fun t => F t + H t) (fun t => G t + I t) := by
  exact (h.error.add k.error).eq (Eventually.of_forall (fun _ => sub_add_sub_comm _ _ _ _))

lemma Tracks.sub (h : Tracks n F G) {I : ℝ → X} (k : Tracks n H I) :
    Tracks n (fun t => F t - H t) (fun t => G t - I t) := by
  exact (h.error.sub k.error).eq (Eventually.of_forall (fun _ => sub_sub_sub_comm _ _ _ _))

lemma Tracks.norm (h : Tracks n F G) :
    Tracks n (fun t => ‖F t‖) (fun t => ‖G t‖) :=
  h.error.dom (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]
    exact abs_norm_sub_norm_le _ _)

lemma Tracks.mul {f g : ℝ → ℝ} (h : Tracks n l m) (k : Tracks n f g)
    (hl : Decay 0 l) (hg : Decay 0 g) :
    Tracks n (fun t => l t * f t) (fun t => m t * g t) := by
  have a : Decay n (fun t => l t * (f t - g t)) := by
    simpa only [Nat.zero_add] using hl.mul k.error
  have b : Decay n (fun t => (l t - m t)*g t) := by
    simpa only [Nat.add_zero] using h.error.mul hg
  exact (a.add b).eq (Eventually.of_forall fun _ => by ring)

lemma Tracks.smul [NormedSpace ℝ X] (h : Tracks n l m) (k : Tracks n F G)
    (hl : Decay 0 l) (hg : Decay 0 G) :
    Tracks n (fun t => l t • F t) (fun t => m t • G t) := by
  have a : Decay n (fun t => l t • (F t - G t)) := by
    simpa only [Nat.zero_add] using hl.smul k.error
  have b : Decay n (fun t => (l t - m t) • G t) := by
    simpa only [Nat.add_zero] using h.error.smul hg
  exact (a.add b).eq (Eventually.of_forall fun _ => by module)

lemma Tracks.const_smul [NormedSpace ℝ X] (h : Tracks n F G) (c : ℝ) :
    Tracks n (fun t => c • F t) (fun t => c • G t) :=
  (h.error.const_smul c).eq (Eventually.of_forall fun _ => smul_sub _ _ _)

lemma Tracks.inv (h : Tracks n l m) (ha : 0 < a)
    (hl : ∀ᶠ t in atTop, a ≤ l t) (hm : ∀ᶠ t in atTop, a ≤ m t) :
    Tracks n (fun t => (l t)⁻¹) (fun t => (m t)⁻¹) := by
  refine (h.symm.error.div (mul_pos ha ha)
    (m:=fun t => l t*m t) ?_).eq ?_
  · filter_upwards [hl,hm] with t ht kt
    exact mul_le_mul ht kt ha.le (ha.le.trans ht)
  filter_upwards [hl,hm] with t ht kt
  have := ha.trans_le ht
  have := ha.trans_le kt
  field_simp

lemma Tracks.congr (h : Tracks n F G) {I : ℝ → X}
    (a : ∀ᶠ t in atTop, F t = H t) (b : ∀ᶠ t in atTop, G t = I t) : Tracks n H I := by
  apply h.error.eq
  filter_upwards [a,b] with t ht kt
  rw [ht,kt]

end Tidal.Scattering

end ThreeBody.Space
