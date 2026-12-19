module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {a b f g w : ps}

/-- Euler differential operator and its diagonal entries. -/
def tick (f : ps) := px * δ f

lemma tick_coeff (f : ps) (j : ℕ) :
    PowerSeries.coeff j (tick f)=j*PowerSeries.coeff j f := by
  cases j with
  | zero =>
    rw [tick,PowerSeries.coeff_zero_eq_constantCoeff,map_mul,PowerSeries.constantCoeff_X]
    simp
  | succ j =>
    rw [tick,show px * δ f=px^1 * δ f by rw [pow_one],
      PowerSeries.coeff_X_pow_mul,PowerSeries.coeff_derivative]
    simp [mul_comm]

lemma tick_monomial (j : ℕ) : tick (px^j) = pc (j:ℝ)*px^j := by
  ext i
  rw [tick_coeff,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  split <;> simp_all

lemma tick_mul (a b : ps) : tick (a*b)=a*tick b+b*tick a := by
  simp only [tick,Derivation.leibniz,smul_eq_mul]
  ring

lemma resonance (n : ℕ) (l : tick f=pc (n:ℝ)*f) :
    ∃ c : ℝ, f=pc c*px^n := by
  refine ⟨PowerSeries.coeff n f,?_⟩
  apply PowerSeries.ext
  intro i
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow]
  split
  · subst i; simp
  rename_i h
  have d := congrArg (PowerSeries.coeff i) l
  rw [tick_coeff,PowerSeries.coeff_C_mul] at d
  have a : (i:ℝ) ≠ n := by exact_mod_cast h
  have t : ((i:ℝ)-n)*PowerSeries.coeff i f=0 := by rw [sub_mul,d,sub_self]
  exact ((mul_eq_zero.mp t).resolve_left (sub_ne_zero.mpr a)).trans (mul_zero _).symm

end Foam
