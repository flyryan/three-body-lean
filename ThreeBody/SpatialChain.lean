module

public import ThreeBody.SpatialSmall

/-! # A term budget for a chain of short series with rounding at each step -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Steps

variable {v w : ℝ → Sphere} {A B : Sphere} {N j : ℕ} {b d ε δ : ℝ}

def elapsed (δ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => elapsed δ u j + expanded δ (u j)

def chain (M : Masses) (e : ℝ) (N : ℕ) (u : ℕ → ℝ) (B : Sphere) : ℕ → Sphere
  | 0 => B
  | j+1 => advance M e N (u j) (chain M e N u B j)

def termsNeeded (bits steps : ℕ) := bits + 3*steps + 2

variable {angles : ℕ → ℝ} {Y : ℕ → Sphere} {m bits : ℕ}

/-- Accuracy of the arithmetic at each individual step. This places no
restriction on correlations or signs of the errors. -/
structure Rounded (M : Masses) (e : ℝ) (B : Sphere) (angles : ℕ → ℝ) (Y : ℕ → Sphere)
    (N m : ℕ) : Prop where
  initial : ‖B - Y 0‖ ≤ (1/2:ℝ)^N
  step : ∀ i < m, ‖advance M e N (angles i) (Y i) - Y (i+1)‖ ≤ (1/2:ℝ)^N

lemma exact_chain (M : Masses) (e : ℝ) (B : Sphere) (angles : ℕ → ℝ) (N m : ℕ) :
    Rounded M e B angles (chain M e N angles B) N m := by
  constructor
  · simp only [chain,sub_self,norm_zero]
    positivity
  intro i _
  rw [chain,sub_self,norm_zero]
  positivity

theorem propagate (hv : Bounded M e v) (hs : ∀ s, sq (v s) = 1)
    (hu : ∀ i < m, |angles i| ≤ 1/2) (hy : Rounded M e (v 0) angles Y N m)
    (hj : j ≤ m) :
    ‖v (elapsed (width M e) angles j) - Y j‖ ≤ 3*8^j*(1/2:ℝ)^N := by
  induction j with
  | zero =>
    rw [elapsed,pow_zero,mul_one]
    exact hy.initial.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  | succ j ih =>
    rw [elapsed]
    have h := local_error hv (hs (elapsed (width M e) angles j)) (hu j hj) N (Y j)
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (advance M e N (angles j) (Y j)) _).trans ?_
    have he := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n := j))
      (by positivity : (0:ℝ) ≤ (1/2)^N)
    rw [pow_succ]
    linarith only [he,h,hy.step j hj,ih (by omega),show (0:ℝ) ≤ (1/2)^N by positivity]

lemma order_bound (hj : j ≤ m) (bits : ℕ) :
    3*8^j*(1/2:ℝ)^termsNeeded bits m < (1/2:ℝ)^bits := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hj)
      (by norm_num : (0:ℝ) ≤ 3)) (by positivity)) ?_
  rw [termsNeeded,pow_add,pow_add,pow_mul]
  have h : (8:ℝ)^m * ((1/2:ℝ)^3)^m = 1 := by rw [←mul_pow]; norm_num
  nlinarith only [congrArg (fun x : ℝ => x * (1/2:ℝ)^bits) h,
    show (0:ℝ) < (1/2)^bits by positivity]

theorem budget (H : Run M e z) (hu : ∀ i < m, |angles i| ≤ 1/2)
    (hy : Rounded M e (pack (z 0) 0) angles Y (termsNeeded bits m) m)
    (hj : j ≤ m) :
    ‖globe M e z (elapsed (width M e) angles j) - Y j‖ < (1/2:ℝ)^bits := by
  rw [←H.globe_zero] at hy
  exact (propagate (bounded_globe H) (fun _ => sq_pack _ _) hu hy hj).trans_lt (order_bound hj _)

theorem exact_budget (H : Run M e z) (hu : ∀ i < m, |angles i| ≤ 1/2)
    (bits : ℕ) (hj : j ≤ m) :
    ‖globe M e z (elapsed (width M e) angles j) -
      chain M e (termsNeeded bits m) angles (pack (z 0) 0) j‖ < (1/2:ℝ)^bits :=
  budget H hu (exact_chain _ _ _ _ _ _) hj

end Steps

end ThreeBody.Space
