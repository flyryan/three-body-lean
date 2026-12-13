module

public import ThreeBody.RadialSeriesRate

/-! # Two finite time formulas with opposite derivative errors -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

/-- The first n positive terms. The zeroth partial sum is zero. -/
def partialTime : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, x, y => partialTime n x y + x * y^n * 2 / ((2*(n:ℝ)+1)*(2*n+3))

def tailSize (n : ℕ) (x y : ℝ) := x * y^n / (2*(n:ℝ)+1)

def cap (n : ℕ) (x y : ℝ) := partialTime n x y + tailSize n x y

theorem base (x y : ℝ) : partialTime 1 x y = 2*x/3 := by
  simp [partialTime]
  ring

theorem cap_zero (x y : ℝ) : cap 0 x y = x := by simp [cap,partialTime,tailSize]

theorem term_rate (h : Rates U B v t) (n : ℕ) :
    HasDerivAt (fun s => U s * B s ^ n)
      (v * B t ^ n * (((3-B t)/2) + n*(1-B t))) t := by
  obtain ⟨hu,d,hb,hd⟩ := h
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    convert! (ih.mul hb) using 1
    · ext x
      rw [pow_succ,←mul_assoc]
      rfl
    push_cast
    rw [mul_right_comm (U t) _ d,hd,pow_succ]
    ring

theorem partial_rate (h : Rates U B v t) (n : ℕ) :
    HasDerivAt (fun s => partialTime n (U s) (B s))
      (v*(1-B t^n/(2*n+1))) t := by
  induction n with
  | zero => simpa [partialTime] using (hasDerivAt_const t (0:ℝ))
  | succ n ih =>
    have h' := ((term_rate h n).mul_const 2).div_const ((2*(n:ℝ)+1)*(2*n+3))
    convert! ih.add h' using 1
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem cap_rate (h : Rates U B v t) (n : ℕ) :
    HasDerivAt (fun s => cap n (U s) (B s))
      (v*(1+B t^n*(1-B t)/2)) t := by
  convert! (partial_rate h n).add ((term_rate h n).div_const (2*(n:ℝ)+1)) using 1
  field_simp
  ring

end ThreeBody.Sundman.RadialSeries
