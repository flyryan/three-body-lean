module

public import ThreeBody.SpaceSharedFull

/-! # Finite orders and precisions for a rational disk argument -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

lemma interior (hq : |q| < 1) : |(q:ℝ)| < 1 := by exact_mod_cast hq

def tailAt (q : ℚ) (m : ℕ) := 3 * |q|^(m+1) / (1-|q|)

lemma tailAt_cast (q : ℚ) (m : ℕ) :
    (tailAt q m:ℝ) = seriesRemainder |(q:ℝ)| (m+1) := by
  simp only [tailAt,seriesRemainder,Rat.cast_div,Rat.cast_pow,Rat.cast_abs,Rat.cast_mul,
    Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat]

lemma tail_exists (hq : |q| < 1) (n : ℕ) : ∃ m, tailAt q m ≤ Search.noise (n+1) := by
  have h := (seriesRemainder_tendsto (abs_nonneg _) (interior hq)).eventually
    (gt_mem_nhds (Search.noise_pos (n+1)))
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  refine ⟨k,?_⟩
  have hh : (tailAt q k:ℝ) < (Search.noise (n+1):ℝ) := by
    rw [tailAt_cast]
    exact hk _ (Nat.le_succ k)
  exact_mod_cast hh.le

def order (q : ℚ) (hq : |q| < 1) (n : ℕ) := Nat.find (tail_exists hq n) + 1

lemma order_pos (hq : |q| < 1) (n : ℕ) : 0 < order q hq n := Nat.zero_lt_succ _

lemma order_bound (hq : |q| < 1) (n : ℕ) :
    seriesRemainder |(q:ℝ)| (order q hq n) ≤ (Search.noise (n+1):ℝ) := by
  rw [order,←tailAt_cast]
  exact_mod_cast Nat.find_spec (tail_exists hq n)

lemma extra_exists (hq : |q| < 1) : ∃ k, Search.noise k ≤ 1-|q| := by
  have h : 0 < 1-|(q:ℝ)| := sub_pos.mpr (interior hq)
  obtain ⟨k,hk⟩ := (gap_zero.eventually (gt_mem_nhds h)).exists
  have hw : (Search.noise k:ℝ) ≤ 1-|(q:ℝ)| := by
    rw [cast_noise]; exact (show gap k < _ from hk).le
  exact ⟨k,by exact_mod_cast hw⟩

def extra (q : ℚ) (hq : |q| < 1) := Nat.find (extra_exists hq)

def digits (q : ℚ) (hq : |q| < 1) (n : ℕ) := n+2+extra q hq

lemma digits_ok (hq : |q| < 1) (n : ℕ) :
    2*(Search.noise (digits q hq n):ℝ) ≤ (1-|(q:ℝ)|) * (Search.noise (n+1):ℝ) := by
  have he : (Search.noise (extra q hq):ℝ) ≤ 1-|(q:ℝ)| := by
    unfold extra
    exact_mod_cast Nat.find_spec (extra_exists hq)
  refine le_trans (b := (Search.noise (extra q hq):ℝ) * (Search.noise (n+1):ℝ)) ?_
    (mul_le_mul_of_nonneg_right he (Search.noise_pos _).le)
  rw [digits,cast_noise,cast_noise,cast_noise,pow_add,pow_add,pow_succ]
  exact le_of_eq (by ring)

end Reading

end ThreeBody.Space
