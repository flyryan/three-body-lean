module

public import ThreeBody.SpaceFlyoutWaveGaussian

/-! # Reducing the launch polynomial to real powers -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
noncomputable def realState (p k : ℝ) : State :=
  { origin p k with
    u := ((left k:ℂ)+right k)/2
    v := Complex.I*((right k:ℂ)-left k)/2 }

lemma real_a : (realState p k).A = (left k:ℂ) := by
  simp only [State.A,realState]
  linear_combination ((right k:ℂ)-left k)/2 * Complex.I_sq

lemma real_b : (realState p k).B = (right k:ℂ) := by
  simp only [State.B,realState]
  linear_combination ((left k:ℂ)-right k)/2 * Complex.I_sq

noncomputable def scalar (p k : ℝ) (m : Mode) :=
  (left k)^(m.a+m.c) * (right k)^(m.b+m.d) * (p/frequency k)^m.e *
    (3*k*frequency k/4)^m.k

lemma phase_out (p k : ℝ) (m : Mode) :
    m.val (origin p k) = (scalar p k m:ℂ)*
      ((2-Complex.I)^(m.a+m.b)*conj ((2-Complex.I)^(m.c+m.d))*Mode.sign m.i) := by
  rw [Mode.val,launch_left,launch_right,scalar]
  simp only [origin,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zpow,
    map_mul,map_pow,Complex.conj_ofReal,pow_add,mul_pow]
  ring

lemma polar_out (p k : ℝ) (m : Mode) :
    m.val (realState p k) = (scalar p k m:ℂ)*Mode.sign m.i := by
  rw [Mode.val,real_a,real_b,scalar,Complex.conj_ofReal,Complex.conj_ofReal]
  simp only [realState,origin,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zpow,pow_add]
  ring

noncomputable def readTerm (p k : ℝ) (a : Term) :=
  if a.mode.i then (0:ℝ) else a.coeff * scalar p k a.mode

lemma readTerm_eq (p k : ℝ) (a : Term) :
    (a.val (realState p k)).re = readTerm p k a := by
  rw [Term.val,polar_out,←Complex.ofReal_ratCast,Orbit.real_mul_re,readTerm,Mode.sign]
  split <;> simp

lemma rotate_eq (p k : ℝ) (a : Term) :
    ((term a).val (realState p k)).re = (a.val (origin p k)).re := by
  rw [readTerm_eq,Term.val,phase_out,←Complex.ofReal_ratCast,Orbit.real_mul_re,
    Orbit.real_mul_re,orientation_eq,readTerm,term]
  simp only [scalar,rotate,Bool.false_eq_true,↓reduceIte,Nat.add_zero,Rat.cast_mul,
    Rat.cast_intCast]
  ring

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
