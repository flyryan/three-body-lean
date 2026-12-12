module

public import ThreeBody.SevenPlan

/-! # From per-step error estimates to a readout radius at every requested precision -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven.Plan

/-- A bound on the accumulated roundoff at one node of a series graph,
with the coefficients weighted by powers of eight. -/
theorem weighted (b : ℕ) :
    ((degree b:ℝ)+1) * 8^degree b * unit b ≤ (1:ℝ) / 2^80 := by
  have h : degree b + 1 ≤ 2 ^ ((degree b).log2 + 1) := Nat.lt_log2_self
  have h' : (degree b:ℝ)+1 ≤ 2^((degree b).log2 + 1) := by exact_mod_cast h
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h'
    (show (0:ℝ) ≤ 8^degree b by positivity)) (show 0 ≤ unit b by unfold unit; positivity))
  rw [unit,precision,show (8:ℝ) = 2^3 from by norm_num,← pow_mul,
    pow_add (2:ℝ) (3*degree b+((degree b).log2+1)) 80,pow_add (2:ℝ) (3*degree b)]
  apply le_of_eq
  field_simp

theorem propagated (b : ℕ) :
    ((2:ℝ)^8 / 8^degree b) * 2^120 ≤ eta b / 4 := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (degree_range b).1
  rw [pow_add] at h
  rw [eta,pow_add,show (8:ℝ) = 2^3 from by norm_num,←pow_mul]
  field_simp
  linarith only [h]

theorem rounding (b : ℕ) : ((degree b:ℝ)+1)*unit b ≤ eta b / 4 := by
  have h := weighted b
  have hi : ((degree b:ℝ)+1)*unit b ≤ 2^8 / 8^degree b * 2^120 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [h]
  exact hi.trans (propagated b)

/-- Rounded Horner evaluation. The coefficients are stored exactly and
the result of adding each coefficient is rounded down to a dyadic. -/
def horner (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: l => a + x * horner x l

def down (b : ℕ) (z : ℝ) : ℝ := ⌊z / unit b⌋ * unit b

def evaluate (b : ℕ) (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: l => down b (a + x * evaluate b x l)

theorem down_error (b : ℕ) (z : ℝ) : |down b z-z| ≤ unit b := by
  have hu : 0 < unit b := by unfold unit; positivity
  have hl := (le_div_iff₀ hu).mp (Int.floor_le (z/unit b))
  have hr := (div_lt_iff₀ hu).mp (Int.lt_floor_add_one (z/unit b))
  unfold down
  exact abs_le.mpr ⟨by linarith only [hr],by linarith only [hl,hu]⟩

theorem evaluation (b : ℕ) {x : ℝ} (hx : |x| ≤ 1) (l : List ℝ) :
    |evaluate b x l - horner x l| ≤ l.length * unit b := by
  induction l with
  | nil => simp [evaluate,horner]
  | cons a l ih =>
    rw [evaluate,horner,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (abs_sub_le _ (a + x * evaluate b x l) _).trans ?_
    rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul,add_mul,one_mul,add_comm (l.length * unit b)]
    exact add_le_add (down_error _ _) ((mul_le_of_le_one_left (abs_nonneg _) hx).trans ih)

/-- The full trajectory error and the polynomial representation of the
predictor are hypotheses. The precision arithmetic is proved for all b. -/
theorem readout (b : ℕ) {x y : ℝ} {l : List ℝ}
    (hx : |x| ≤ 1) (hn : l.length = degree b+1)
    (h : |horner x l-y| ≤ 2^8 / 8^degree b * 2^120) :
    |evaluate b x l - y| ≤ eta b := by
  have ht := evaluation b hx l
  rw [hn,Nat.cast_add,Nat.cast_one] at ht
  have hη : 0 < eta b := by unfold eta; positivity
  refine (abs_sub_le _ (horner x l) _).trans ?_
  linarith only [ht,rounding b,h,propagated b,hη]

end Seven.Plan

end ThreeBody
