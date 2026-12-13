module

public import ThreeBody.ClockCount
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The separation of the phases at a scheduled observation

No floating point reduction of a large angle is used. For each proposed
integer k, the error from the ideal congruence is at most M/N turns.
-/
@[expose] public section
noncomputable section
namespace ThreeBody.Probes

def ratio (N p r : ℕ) : ℝ := 1 + ((N:ℝ)-r)/(p*(N:ℝ))
def phase (N p r : ℕ) (s : ℝ) : ℝ := (N + s)*ratio N p r
def slip (N p r k : ℕ) : ℝ := (k:ℝ)*r/(p*(N:ℝ))
def anchor (N p k : ℕ) : ℤ := (N:ℤ)+k+(↑(N/p) : ℤ)

variable {N p r k M : ℕ}

theorem exact_phase (hn : 0 < N) (hp : 0 < p) (hd : p ∣ N) (k r : ℕ) :
    phase N p r k = (anchor N p k : ℝ) + ((k:ℝ)-r)/p - slip N p r k := by
  have he : ((N/p:ℕ) : ℝ) * p = N := by exact_mod_cast Nat.div_mul_cancel hd
  unfold phase ratio anchor slip
  simp only [Int.cast_add,Int.cast_natCast]
  field_simp
  linarith only [congrArg (fun x : ℝ => x*N) he]

theorem slip_bound (hn : 0 < N) (hr : r < p) (hk : k < M) :
    0 ≤ slip N p r k ∧ slip N p r k < (M:ℝ)/N := by
  have hp := Nat.zero_lt_of_lt hr
  have h1 : (k:ℝ)*r < M*(p:ℝ) := by
    exact_mod_cast Nat.mul_lt_mul_of_lt_of_lt hk hr
  unfold slip
  refine ⟨by positivity,?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right h1 (show (0:ℝ) < N by positivity)]

lemma congruence (hr : r < p) :
    k%p = r ↔ ∃ j : ℤ, (k:ℤ)-r = p*j := by
  change k%p = r ↔ (p:ℤ) ∣ (k:ℤ)-r
  rw [← Nat.modEq_iff_dvd]
  change k%p = r ↔ r%p = k%p
  rw [Nat.mod_eq_of_lt hr,eq_comm]

theorem near (hn : 0 < N) (hr : r < p) (hd : p ∣ N) (hk : k < M)
    (h : k%p = r) :
    ∃ j : ℤ, |phase N p r k - j| < (M:ℝ)/N := by
  have hp := Nat.zero_lt_of_lt hr
  obtain ⟨i,hi⟩ := (congruence hr).mp h
  have he : (k:ℝ)-r = p*(i:ℝ) := by exact_mod_cast hi
  refine ⟨anchor N p k + i,?_⟩
  rw [exact_phase hn hp hd,he,mul_div_cancel_left₀ _ (by positivity),Int.cast_add]
  obtain ⟨ha,hb⟩ := slip_bound hn hr hk
  rw [abs_lt]
  constructor <;> linarith only [ha,hb]

theorem far (hn : 0 < N) (hr : r < p) (hd : p ∣ N) (hk : k < M)
    (h : k%p ≠ r) (j : ℤ) :
    1/(p:ℝ) - (M:ℝ)/N < |phase N p r k - j| := by
  have hp := Nat.zero_lt_of_lt hr
  let m := (k:ℤ)-r-p*(j-anchor N p k)
  have hm : m ≠ 0 :=
    sub_ne_zero.mpr (fun he => h ((congruence hr).mpr ⟨_,he⟩))
  have h1 : (1:ℤ) ≤ |m| := by have := abs_pos.mpr hm; omega
  have h2 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast h1
  have hh : (1:ℝ)/p ≤ |(m:ℝ)/p| := by
    rw [abs_div,abs_of_pos (show 0 < (p:ℝ) by positivity)]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have he : (m:ℝ)/p = phase N p r k - j + slip N p r k := by
    rw [exact_phase hn hp hd]
    unfold m
    push_cast
    field_simp
    ring
  rw [he] at hh
  obtain ⟨ha,hb⟩ := slip_bound hn hr hk
  have hh' := hh.trans (abs_add_le _ _)
  rw [abs_of_nonneg ha] at hh'
  linarith only [hh',hb]

end ThreeBody.Probes
