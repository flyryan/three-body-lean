module

public import ThreeBody.SpatialBallFlow

/-! # Rational correction of approximate centers into the ball -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Steps

variable {v w : ℝ → Sphere} {A B : Sphere} {N j : ℕ} {b d ε δ : ℝ}

lemma sq_lower (B : Sphere) : ‖B‖^2 ≤ sq B := by
  have h (x y : ℝ) : (max x y)^2 ≤ x^2+y^2 := by
    rcases le_total x y with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  rw [Prod.norm_def,sq,add_assoc]
  apply (h _ _).trans
  refine add_le_add (norm_square_le _) ?_
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  simpa only [sq_abs] using h |B.2.1| |B.2.2|

lemma sq_upper (B : Sphere) : sq B ≤ 8*‖B‖^2 := by
  have h {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
      (p : E × F) : ‖p.1‖^2 + ‖p.2‖^2 ≤ 2*‖p‖^2 := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg p.1) (norm_fst_le p) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg p.2) (norm_snd_le p) 2
    linarith
  have ht (p : U × U × U) : ‖p.1‖^2 + ‖p.2.1‖^2 + ‖p.2.2‖^2 ≤ 3*‖p‖^2 := by
    linarith only [h p.2,pow_le_pow_left₀ (norm_nonneg p.1) (norm_fst_le p) 2,
      pow_le_pow_left₀ (norm_nonneg p.2) (norm_snd_le p) 2]
  unfold sq sizeSq R r₁ r₂ r₃
  have hh := h B.2
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at hh
  linarith only [ht B.1.1,ht B.1.2,h B.1,hh,
    pow_le_pow_left₀ (norm_nonneg B.1) (norm_fst_le B) 2,
    pow_le_pow_left₀ (norm_nonneg B.2) (norm_snd_le B) 2]

lemma sq_line (A B : Sphere) (r : ℝ) :
    sq (A - r • B) = r * sq (A-B) + (1-r)*(sq A-r*sq B) := by
  simp only [sq,sizeSq,R,r₁,r₂,r₃,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

/-- No square root or comparison is needed. -/
def shrink (B : Sphere) : Sphere := (2 / (1 + sq B)) • B

lemma shrink_ball (B : Sphere) : sq (shrink B) ≤ 1 := by
  have := length_nonneg B
  rw [shrink,sq_smul]
  field_simp
  nlinarith only [sq_nonneg (sq B-1)]

lemma shrink_near (h : sq A = 1) (B : Sphere) : ‖A - shrink B‖ ≤ 4*‖A-B‖ := by
  have hp := length_nonneg B
  have hr : 2 / (1 + sq B) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hd : (1-2 / (1 + sq B))*(1-2 / (1 + sq B)*sq B) ≤ 0 := by
    field_simp
    nlinarith only [sq_nonneg (sq B-1)]
  have he := sq_lower (A - shrink B)
  rw [shrink,sq_line,h] at he
  unfold shrink
  nlinarith only [he,hd,mul_le_mul_of_nonneg_right hr (length_nonneg (A-B)),
    sq_upper (A-B),norm_nonneg (A-B)]

end Steps

end ThreeBody.Space
