module

public import ThreeBody.SpaceRarityJoinMode

/-! # Exact Jacobian for the supporting pair -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero
open Rarity.Arc

open Rarity.Opt

/-- Symbolic partial with the mean and support slope held constant. -/
def partialRow (i : Bool) : Expr → Expr
  | .mean | .share | .num _ => 0
  | .time => if i then 1 else 0
  | .angle => if i then 0 else 1
  | .neg f => -partialRow i f
  | .add f g => partialRow i f + partialRow i g
  | .sub f g => partialRow i f - partialRow i g
  | .mul f g => partialRow i f * g + f * partialRow i g

theorem partial_value (r w t d : ℝ) (e : Expr) :
    (partialRow true e).scalar r w t d=(Jet.real r w t d e).dx ∧
    (partialRow false e).scalar r w t d=(Jet.real r w t d e).dy := by
  unfold Jet.real
  induction e with
  | mean | share | num | time | angle => exact ⟨rfl,rfl⟩
  | neg g ih =>
    simp only [partialRow,show ∀ x : Expr, -x = .neg x from fun _ => rfl,
      Expr.scalar,Jet.eval,Jet.neg,ih.1,ih.2,and_self]
  | add f g hf hg =>
    simp only [partialRow,show ∀ x y : Expr, x+y = .add x y from fun _ _ => rfl,
      Expr.scalar,Jet.eval,Jet.plus,hf.1,hf.2,hg.1,hg.2,and_self]
  | sub f g hf hg =>
    simp only [partialRow,show ∀ x y : Expr, x-y = .sub x y from fun _ _ => rfl,
      Expr.scalar,Jet.eval,Jet.minus,hf.1,hf.2,hg.1,hg.2,and_self]
  | mul f g hf hg =>
    have h := Jet.val_real r w t d
    unfold Jet.real at h
    simp only [partialRow,show ∀ x y : Expr, x+y = .add x y from fun _ _ => rfl,
      show ∀ x y : Expr, x*y = .mul x y from fun _ _ => rfl,
      Expr.scalar,Jet.eval,Jet.times,hf.1,hf.2,hg.1,hg.2,h,and_self]

def jacobian : Expr :=
  partialRow true eqn * partialRow false env - partialRow false eqn * partialRow true env

def required : List Expr := [eqn, env, Opt.change, jacobian]

theorem jacobian_value (r w t d : ℝ) :
    jacobian.scalar r w t d =
    (Jet.real r w t d eqn).dx*(Jet.real r w t d env).dy -
    (Jet.real r w t d eqn).dy*(Jet.real r w t d env).dx := by
  rw [←(partial_value r w t d eqn).1,←(partial_value r w t d eqn).2,
    ←(partial_value r w t d env).1,←(partial_value r w t d env).2]
  rfl

end TestZero

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
