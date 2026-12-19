module

public import Axis.Truncate

/-! Terms whose denominators are units at the chosen center. -/
@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}


def res (v : Valuation E Γ) (a z : E) : E :=
  branch v ((1-z^2)/(1-a^2))
def dg (v : Valuation E Γ) (a z : E) : E := (res v a z)⁻¹ ^ 3
def reg (v : Valuation E Γ) (a z : E) : E := (z*(1-z^2))*dg v a z

structure Regular (B : Subfield E) (a : E) : Prop where
  mem : a∈B
  nz : 1-a^2≠0

namespace Regular
variable {a : E}
variable (k : Regular B a)
include k

theorem den (h : Zone v B) : v (1-a^2)=1 :=
  h.fixed (B.sub_mem B.one_mem (B.pow_mem k.mem _)) k.nz

theorem frac (h : Zone v B) (n : v (z-a)<1) :
    v ((1-z^2)/(1-a^2)-1) ≤ v (z-a) := by
  have f := ((Approx.const (v:=v) bone).sub
    ((Approx.of_error le_rfl n (h.le k.mem)).pow 2)).error
  rw [div_sub_one k.nz]
  exact bdiv f (k.den h)

variable [IsAlgClosed E] [CharZero E]
theorem root (h : Zone v B) (n : v (z-a)<1) :
    Approx v (v (z-a)) (res v a z) 1 :=
  branch_error h (k.frac h n) n

theorem unit (h : Zone v B) (n : v (z-a)<1) :
    v (res v a z)=1 := (k.root h n).sameValue n (map_one v)

omit [CharZero E] in
theorem square (h : Zone v B) (n : v (z-a)<1) :
    (1-a^2)*(res v a z)^2=1-z^2 := by
  rw [res,(choose_branch ((k.frac h n).trans_lt n)).1,mul_div_cancel₀ _ k.nz]

theorem deriv (h : Zone v B) (n : v (z-a)<1) :
    Approx v (v (z-a)) (dg v a z) 1 := by
  simpa only [dg,inv_one,one_pow] using ((k.root h n).inv n (map_one v)).pow 3

theorem approx (h : Zone v B) (n : v (z-a)<1) :
    Approx v (v (z-a)) (reg v a z) (a*(1-a^2)) := by
  have s := Approx.of_error le_rfl n (h.le k.mem)
  simpa only [reg,mul_one] using (s.mul ((Approx.const bone).sub (s.pow 2))).mul
    (k.deriv h n)
end Regular
end Axis
