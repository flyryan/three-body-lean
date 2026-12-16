module

public import ThreeBody.SpaceRarityPriority

/-! # The velocity polynomial along the full branch -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}
open Narrow

def tangent (k t : ℝ) (e : Expr) : Row ℝ :=
  Expr.run (fun i => (i:ℝ))
    ⟨track k t,(trackRate k t).u,0⟩
    ⟨gapRate k t,(trackRate k t).v,0⟩ ⟨t,t,0⟩ ⟨k*t,k*t,0⟩ e

lemma tangent_value (k t : ℝ) (e : Expr) :
    (tangent k t e).val=e.scalar (track k t) (gapRate k t) t (k*t) := by
  unfold tangent
  induction e <;> simp_all only [Expr.scalar,Expr.run,Row.neg,Row.add,Row.sub,Row.mul]

lemma Local.row (h : Local k t) (e : Expr) :
    Dot (fun s => (tangent k s e).val) (tangent k t e).speed t := by
  induction e with
  | mean => exact h.first.da
  | share => exact h.first.dn
  | time => exact Dot.arg h.pos
  | angle => exact (Dot.arg h.pos).scale k
  | num i =>
    simp only [tangent,Expr.run,Nat.cast_zero]
    exact Dot.const _ _
  | neg x i => exact i.neg
  | add x y i j => exact i.plus j
  | sub x y i j => exact i.minus j
  | mul x y i j => exact i.times j

def eP3 (a N T D : Expr) : Expr :=
  D*(-1464120*T - 44982) + N*(D*T*(2969400*T - 1095444) + N*(D*(T*T)*(1834560*T - 3100230) +
    T*(T*(T*(11589480 - 8965530*T) - 379750) - 257055)) + T*(T*(4953900*T - 6181056) + 227850) +
    113460) + T*(772632 - 233730*T) + a*(D*(28224000*T - 1095444) + N*(D*T*(27756540 - 78233400*T)
    + T*(T*(6923700*T + 23178960) - 1139250) - 257055) + T*(-4454100*T - 6181056) +
    a*(D*(-23020200*T - 3100230) + T*(11589480 - 12634650*T)))

def budget : Expr := eP3 .mean .share .time .angle

lemma budget_val (a n t d : ℝ) : budget.scalar a n t d=P3 a n t d := by
  simp only [P3,pow_succ,pow_zero,one_mul]
  rfl

def yieldRate (k t : ℝ) := P3 (track k t) (gapRate k t) t (k*t)/7082460
def changeRate (k t : ℝ) := (tangent k t budget).speed/7082460

lemma Local.budget (h : Local k t) : Dot (yieldRate k) (changeRate k t) t := by
  have he := (h.row Arc.budget).scale (1/7082460)
  simp only [tangent_value,budget_val,one_div,inv_mul_eq_div] at he
  exact he

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
