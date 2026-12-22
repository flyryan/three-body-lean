import TurnStartEnergy

/-! The exact first two corrections to the polar inverse size. -/
namespace Three.TurnStart
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnZero TurnRoots TurnDiff TurnFlat
variable {i j l k d f : K}
local notation "Hz" => logD D z
local notation "pt" => ratio (logD D z) w
local notation "tz" => spin (P.i T) (P.i S) z
local notation "uz" => U z w
local notation "bz" => B z b
local notation "u₀" => polar T S
local notation "b₀" => height γ T S
variable (v : Near P D z w b e γ T S h) (n : w∉P.S)
include v


omit [CharZero K] [CharZero E] in
lemma angular : TurnFlat.Flat P z (extra z (P.i S)) (-2*S) := by
  have c:=(TurnFlat.Flat.const P z S).mul ((square v).sub (TurnFlat.Flat.const P z 2))
  have s:=c.div (normal v).sq v.data (by simp)
  rw [extra]
  convert s using 1
  · rw [map_ofNat]
  · ring

include n in
lemma force :
    TurnFlat.Flat P z (source z (P.i T) (P.i S) uz bz (Hz bz)) (coeff γ T S) := by
  have u:=scaled v n
  have y:=height_flat v n
  have k:=(angular v).add (((y.deriv v.data).add ((TurnFlat.Flat.const P z 4).mul y)).div
    (TurnFlat.Flat.const P z 2) v.data (by norm_num))
  have f:=(((TurnFlat.Flat.const P z (-1)).mul u).mul k).div
    ((TurnFlat.Flat.const P z T).sub (TurnFlat.Flat.const P z S)) v.data (distinct v)
  simp only [map_ofNat,map_neg,map_one] at f
  rw [source,correction]
  convert f using 1
  rw [coeff]
  ring

include n in
theorem polar_jet :
    TurnJet.Jet P z uz u₀ (coeff γ T S) (slope T S) :=
  TurnFlat.cubic v.data (force v n) (transport v)

end
end Three.TurnStart
