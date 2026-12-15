module

public import ThreeBody.SpaceFlyoutDichotomy

/-! # Bounding inverse distances by their endpoint values -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

structure Mixture (s t : ℝ) : Prop where
  ls : 0 ≤ s
  rt : 0 ≤ t
  sum : s+t=1

lemma Mixture.swap (w : Mixture s t) : Mixture t s :=
  ⟨w.rt,w.ls,(add_comm _ _).trans w.sum⟩

lemma Mixture.pos (w : Mixture s t) (ha : 0 < a) (hb : 0 < b) : 0 < s*a + t*b := by
  calc
    0 < min a b := lt_min ha hb
    _ = s * min a b + t * min a b := by rw [←add_mul,w.sum,one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) w.ls)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) w.rt)

lemma Mixture.recip (w : Mixture s t) (ha : 0 < a) (hb : 0 < b) :
    1/(s*a+t*b) ≤ s/a+t/b := by
  have hp := w.pos ha hb
  rw [div_le_iff₀ hp]
  calc
    (1:ℝ) = (s+t)^2 := by rw [w.sum,one_pow]
    _ ≤ (s+t)^2 + s*t*(a-b)^2/(a*b) :=
      le_add_of_nonneg_right (div_nonneg (mul_nonneg (mul_nonneg w.ls w.rt)
        (sq_nonneg _)) (mul_pos ha hb).le)
    _ = _ := by field_simp; ring

lemma Mixture.rms (w : Mixture s t) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (he : c^2 = s*a^2+t*b^2) : s*a+t*b ≤ c := by
  rw [←sq_le_sq₀ (w.pos ha hb).le hc,he]
  have hh := mul_nonneg (mul_nonneg w.ls w.rt) (sq_nonneg (a-b))
  calc
    (s*a+t*b)^2 ≤ (s*a+t*b)^2 + s*t*(a-b)^2 := le_add_of_nonneg_right hh
    _ = (s+t)*(s*a^2+t*b^2) := by ring
    _ = _ := by rw [w.sum,one_mul]

lemma Mixture.bound (w : Mixture s t) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (he : c^2 = s*a^2+t*b^2) :
    1/c ≤ s/a+t/b ∧ 1/c^2 ≤ s/a^2+t/b^2 := by
  refine ⟨(one_div_le_one_div_of_le (w.pos ha hb) (w.rms ha hb hc he)).trans
    (w.recip ha hb),?_⟩
  rw [he]
  exact w.recip (pow_pos ha 2) (pow_pos hb 2)

end Tidal.Endpoint

end ThreeBody.Space
