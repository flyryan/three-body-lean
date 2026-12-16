module

public import ThreeBody.SpaceRarityJets

/-! # Automatic differentiation on the solution curve -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

variable {k t : ℝ}

/-- Along the curve, all rows differentiate correctly, including at either
endpoint of any closed interval strictly inside the localization bounds. -/
theorem Interior.calculation (h : Interior k t) (e : Expr) :
    Dot (fun s => (moving k s e).val) (moving k t e).speed t ∧
    Dot (fun s => (moving k s e).speed) (moving k t e).change t := by
  induction e with
  | mean => exact ⟨h.first.da,h.second.da⟩
  | share => exact ⟨h.first.dn,h.second.dn⟩
  | time => exact ⟨Dot.arg h.pos,Dot.arg h.pos⟩
  | angle => exact ⟨(Dot.arg h.pos).scale k,(Dot.arg h.pos).scale k⟩
  | num i =>
    simp only [moving,Expr.run,Nat.cast_zero]
    exact ⟨Dot.const _ _,Dot.const _ _⟩
  | neg x i => exact ⟨i.1.neg,i.2.neg⟩
  | add x y i j => exact ⟨i.1.plus j.1,i.2.plus j.2⟩
  | sub x y i j => exact ⟨i.1.minus j.1,i.2.minus j.2⟩
  | mul x y i j =>
    refine ⟨i.1.times j.1,?_⟩
    have hs := (i.1.times j.2).plus (i.2.times j.1)
    change Dot _ ((moving k t x).val*(moving k t y).change+
      ((2:ℕ):ℝ)*(moving k t x).speed*(moving k t y).speed+
      (moving k t x).change*(moving k t y).val) _
    exact hs.coeff (by push_cast; ring)

lemma Interior.continuous_val (h : Interior k t) (e : Expr) :
    ContinuousAt (fun s => (moving k s e).val) t :=
  (h.calculation e).1.ordinary.continuousAt

lemma Interior.continuous_speed (h : Interior k t) (e : Expr) :
    ContinuousAt (fun s => (moving k s e).speed) t :=
  (h.calculation e).2.ordinary.continuousAt

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
