module

public import ThreeBody.SpaceRarityDifferential

/-! # The two polynomial conditions along the parameter direction -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
variable {k t : ℝ}

/-- The speed slot now refers to the derivative with respect to log k.
No second derivatives in that parameter are required. -/
def flow (k t : ℝ) (e : Expr) : Row ℝ :=
  Expr.run (fun i => (i:ℝ)) ⟨axis k t,(drift k t).u,0⟩
    ⟨mate k t,(drift k t).v,0⟩ ⟨t,0,0⟩ ⟨k*t,k*t,0⟩ e

lemma flow_val (k t : ℝ) (e : Expr) :
    (flow k t e).val = (moving k t e).val := by
  unfold flow moving
  induction e <;> simp_all only [Expr.run,Row.neg,Row.add,Row.sub,Row.mul]

lemma Lateral.evaluate (h : Lateral k t) (e : Expr) :
    Dot (fun j => (flow j t e).val) (flow k t e).speed k := by
  induction e with
  | mean => exact h.rate.da
  | share => exact h.rate.dn
  | time => exact Dot.const _ _
  | angle => exact h.angle
  | num i =>
    simp only [flow,Expr.run,Nat.cast_zero]
    exact Dot.const _ _
  | neg x i => exact i.neg
  | add x y i j => exact i.plus j
  | sub x y i j => exact i.minus j
  | mul x y i j => exact i.times j

lemma Lateral.calculate (h : Lateral k t) (e : Expr) :
    Dot (fun j => (moving j t e).val) (flow k t e).speed k := by
  simpa only [flow_val] using h.evaluate e

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
