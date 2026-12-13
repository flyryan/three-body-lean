module

public import ThreeBody.SpatialDisc

/-! # The open real diameter parametrizes the entire auxiliary clock -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {v w₁ : ℝ → Sphere} {u b d : ℝ} {B A : Sphere}

variable {δ : ℝ}

def expanded (δ u : ℝ) := δ/2 * Real.log ((1+u)/(1-u))

def compressed (δ s : ℝ) :=
  (Real.exp (2*s/δ) - 1) / (Real.exp (2*s/δ) + 1)

lemma expanded_zero (δ : ℝ) : expanded δ 0 = 0 := by simp [expanded]

lemma half_pos (hu : |u| < 1) : 0 < (1+u)/(1-u) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hu
  exact div_pos (by linarith) (sub_pos.mpr h₂)

lemma toStrip_real (δ : ℝ) (hu : |u| < 1) :
    toStrip δ u = (expanded δ u : ℂ) := by
  rw [expanded,Complex.ofReal_mul,Complex.ofReal_log (half_pos hu).le,toStrip,fraction]
  push_cast
  rfl

lemma compressed_inside (δ s : ℝ) : |compressed δ s| < 1 := by
  have hp := Real.exp_pos (2*s/δ)
  have h := add_pos hp zero_lt_one
  rw [compressed,abs_lt,lt_div_iff₀ h,div_lt_iff₀ h]
  constructor <;> linarith only [hp]

lemma expanded_compressed (hd : 0 < δ) (s : ℝ) : expanded δ (compressed δ s) = s := by
  have he : ∀ x : ℝ, 0 < x → (1+(x-1)/(x+1))/(1-(x-1)/(x+1)) = x := by
    intro x hx
    have hh : 1-(x-1)/(x+1) ≠ 0 := (sub_pos.mpr
      ((div_lt_iff₀ (by positivity)).mpr (by linarith))).ne'
    rw [div_eq_iff hh]
    field_simp
    ring
  rw [expanded,compressed,he _ (Real.exp_pos _),Real.log_exp]
  field_simp

lemma expanded_strict (hd : 0 < δ) : StrictMonoOn (expanded δ) (Ioo (-1) 1) := by
  intro a ha b hb h
  apply mul_lt_mul_of_pos_left _ (by positivity : 0 < δ/2)
  apply Real.log_lt_log (half_pos (abs_lt.mpr ha))
  rw [div_lt_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]
  linarith only [h]

lemma compressed_expanded (hd : 0 < δ) (hu : |u| < 1) :
    compressed δ (expanded δ u) = u :=
  (expanded_strict hd).injOn (abs_lt.mp (compressed_inside _ _))
    (abs_lt.mp hu) (expanded_compressed hd _)

end ThreeBody.Space
