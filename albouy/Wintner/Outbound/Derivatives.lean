module

public import Outbound.Construct
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u b c : E} {F : E → E} {h k : ℝ → E} {a d s t : ℝ}

def vector (b c : E) (h : ℝ → E) (s : ℝ) := b + (1+2*Real.log s) • c + h s

variable (p : Solution F u b h a)
include p

lemma Solution.diff_vector (e : s∈Ioo 0 a) :
    HasDerivAt (vector b (F u) h)
      ((2/s) • F (scaled u b (F u) h s)) s := by
  have l := (((Real.hasDerivAt_log e.1.ne').const_mul 2).const_add 1).smul_const (F u)
  convert (l.const_add b).add (p.derivative s e) using 1
  · rfl
  rw [react,div_eq_mul_inv,smul_sub]
  abel

lemma Solution.diff_scaled [CompleteSpace E] (e : s∈Ioo 0 a) :
    HasDerivAt (scaled u b (F u) h) ((2*s) • vector b (F u) h s) s := by
  have l := diff_integ (cont_work p.path.1).continuousOn e
  have r := (hasDerivAt_id' s).pow 2
  have z := (r.mul ((Real.hasDerivAt_log e.1.ne').const_mul 2)).smul_const (F u)
  convert ((((r.smul_const b).add z).const_add u).add l) using 1
  · funext w
    simp only [scaled,floorTerm,smul_add,smul_smul,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
    module
  have j : s^2*(2*s⁻¹)=2*s := by field_simp [e.1.ne']
  simp only [vector,work,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,j]
  module

def drift (F : E → E) (u b : E) (h : ℝ → E) (s : ℝ) :=
  scaled u b (F u) h s - s^2 • vector b (F u) h s

lemma Solution.diff_drift [CompleteSpace E] (e : s∈Ioo 0 a) :
    HasDerivAt (drift F u b h) ((-2*s) • F (scaled u b (F u) h s)) s := by
  convert (p.diff_scaled e).sub (((hasDerivAt_id' s).pow 2).smul (p.diff_vector e)) using 1
  · rfl
  simp only [Pi.pow_apply,smul_smul,Nat.cast_ofNat,Nat.reduceSub,pow_one,
    show s^2*(2/s)=2*s from by field_simp [e.1.ne']]
  module

end Outbound
