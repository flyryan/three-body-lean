module

public import ThreeBody.SpaceFlyoutWaveCollect

/-! # Rational bounds uniform in the exterior speed and the oscillator phases -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
/-- Allowed exterior speed interval. -/
structure Speed where
  lo : ℚ
  hi : ℚ
  deriving Repr, Inhabited

def Speed.Allows (u : Speed) (p : ℝ) := 0 < u.lo ∧ (u.lo:ℝ) ≤ p ∧ p ≤ (u.hi:ℝ)
def Speed.lower (u : Speed) := 98/100*u.lo
def Speed.upper (u : Speed) := 102/100*u.hi

def aMax : ℚ := 100001/100000
def kMax : ℚ := 1/100000
def zMax : ℚ := 10001/5000000
variable {u : Speed}

lemma speed_pos (h : Region x p b) : 0 < x.S :=
  lt_of_lt_of_le (by have := h.speed;positivity) h.s_lo

lemma speed_bounds (h : Region x p b) (hu : u.Allows p) :
    0 < (u.lower:ℝ) ∧ (u.lower:ℝ) ≤ x.S ∧ x.S ≤ (u.upper:ℝ) := by
  simp only [Speed.lower,Speed.upper]
  push_cast
  have hl : 0 < (u.lo:ℝ) := by exact_mod_cast hu.1
  exact ⟨by positivity,le_trans (mul_le_mul_of_nonneg_left hu.2.1 (by norm_num)) h.s_lo,
    le_trans h.s_hi (mul_le_mul_of_nonneg_left hu.2.2 (by norm_num))⟩

def Speed.major (u : Speed) (e : ℤ) : ℚ :=
  if 0 ≤ e then u.upper^e else u.lower^e

lemma speed_major (h : Region x p b) (hu : u.Allows p) (e : ℤ) :
    ‖(x.S:ℂ)^e‖ ≤ (u.major e:ℝ) := by
  have hs := speed_pos h
  obtain ⟨hl,hm,hn⟩ := speed_bounds h hu
  rw [norm_zpow,Complex.norm_of_nonneg hs.le,Speed.major]
  split
  next he => rw [Rat.cast_zpow];exact zpow_le_zpow_left₀ he hs.le hn
  next he =>
    rw [Rat.cast_zpow]
    have hb := zpow_le_zpow_left₀ (show 0 ≤ -e by omega) hl.le hm
    rw [zpow_neg,zpow_neg] at hb
    exact (inv_le_inv₀ (zpow_pos hl _) (zpow_pos hs _)).mp hb

lemma Mode.sign_one (i : Bool) : ‖Mode.sign i‖ = 1 := by cases i <;> simp [Mode.sign]

def Mode.weight (m : Mode) (u : Speed) : ℚ :=
  aMax^(m.a+m.b+m.c+m.d) * u.major m.e * kMax^m.k

lemma Mode.major (h : Region x p b) (hu : u.Allows p) (m : Mode) :
    ‖m.val x‖ ≤ (m.weight u:ℝ) := by
  have ha : ‖x.A‖ ≤ (aMax:ℝ) := by unfold aMax;push_cast;exact h.A_le
  have hc : ‖x.B‖ ≤ (aMax:ℝ) := by unfold aMax;push_cast;exact h.B_le
  have hk : ‖(x.K:ℂ)‖ ≤ (kMax:ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,kMax];push_cast;exact h.k_le
  simp only [val,weight,norm_mul,norm_pow,Complex.norm_conj,sign_one,mul_one,
    Rat.cast_mul,Rat.cast_pow,pow_add]
  have he := speed_major h hu m.e
  have ht := (norm_nonneg _).trans he
  have hab := (norm_nonneg _).trans ha
  gcongr

def Term.weight (t : Term) (u : Speed) : ℚ := |t.coeff| * t.mode.weight u

lemma Term.major (h : Region x p b) (hu : u.Allows p) (t : Term) :
    ‖t.val x‖ ≤ (t.weight u:ℝ) := by
  rw [val,norm_mul,Complex.norm_ratCast,weight,Rat.cast_mul,Rat.cast_abs]
  exact mul_le_mul_of_nonneg_left (Mode.major h hu _) (abs_nonneg _)

def Row.weight (r : Row) (u : Speed) := (r.data.map (·.weight u)).sum

lemma Row.major (h : Region x p b) (hu : u.Allows p) (r : Row) :
    ‖r.val x‖ ≤ (r.weight u:ℝ) := by
  rw [val,weight]
  induction r.data with
  | nil => simp [total]
  | cons t ts ih =>
    rw [total_cons,List.map_cons,List.sum_cons,Rat.cast_add]
    exact (norm_add_le _ _).trans (add_le_add (t.major h hu) ih)

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
