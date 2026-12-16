module

public import ThreeBody.SpaceRarityBounds
public import ThreeBody.SpaceRarityRows

/-! # The chart at infinity and its one common test point -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Polynomial Turning

lemma primary_at (k x : ℝ) :
    atParam (primary k) x = norm (C k) (C x) 1 Polynomial.X 1 := by
  change (mapRingHom (evalRingHom x)) (primary k)=_
  rw [primary,map_norm]
  simp

lemma sweep_at (k x : ℝ) :
    atParam (sweep k) x = moving (C k) (C x) 1 Polynomial.X 1 := by
  change (mapRingHom (evalRingHom x)) (sweep k)=_
  rw [sweep,map_moving]
  simp

lemma steady_at (k x : ℝ) :
    atParam (steady k) x = quiet (C k) (C x) 1 Polynomial.X 1 := by
  change (mapRingHom (evalRingHom x)) (steady k)=_
  rw [steady,map_quiet]
  simp

lemma primary_eval (k x y : ℝ) :
    eval y (atParam (primary k) x) = norm k x 1 y 1 := by
  rw [primary_at,←coe_evalRingHom,map_norm]
  simp

lemma sweep_eval (k x y : ℝ) :
    eval y (atParam (sweep k) x) = moving k x 1 y 1 := by
  rw [sweep_at,←coe_evalRingHom,map_moving]
  simp

lemma steady_eval (k x y : ℝ) :
    eval y (atParam (steady k) x) = quiet k x 1 y 1 := by
  rw [steady_at,←coe_evalRingHom,map_quiet]
  simp

def strength (k : ℝ) : ℝ := 7683984000000*k^2*(4*k-3)^3

lemma primary_zero (k : ℝ) :
    atParam (primary k) 0 = C (strength k) * (Polynomial.X - C (-60/7)) := by
  apply Polynomial.funext
  intro y
  rw [primary_eval,eval_mul,eval_C,eval_sub,eval_X,eval_C]
  unfold norm wide det thin strength
  ring

lemma sweep_value (k : ℝ) :
    eval (-60/7) (atParam (sweep k) 0) = 23441906250000000*k^3 := by
  rw [sweep_eval]
  unfold moving row4 row5 row6 row7 wide thin det
  ring

set_option maxHeartbeats 3000000 in
lemma steady_value (k : ℝ) :
    eval (-60/7) (atParam (steady k) 0) =
      106573603500000000000000*k^3*(202*k+337) := by
  rw [steady_eval]
  unfold quiet row8 wide thin det
  ring

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
