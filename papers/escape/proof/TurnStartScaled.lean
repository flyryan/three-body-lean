import TurnStartForce

/-! The first estimate on the cube-scaled inverse size and its logarithmic derivative. -/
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
lemma extra_at : Value P (extra z (P.i S)) (-2*S) := by
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have s:=((P.const S).mul ((v.data.vanish.pow 2).sub two)).div ((TurnZero.gap v).pow 2)
    (by simp)
  rw [extra]
  convert s using 1
  ring

include n in
lemma source_at :
    Value P (source z (P.i T) (P.i S) uz bz (Hz bz)) (coeff γ T S) := by
  have four : Value P 4 (4:K):=by simpa using P.nat 4
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have m:=pole_height v n
  have s:=(extra_at v).add (((v.data.quiet.small _ m.reg).add (four.mul m)).div two (by norm_num))
  have u:=((P.one.neg.mul (pole_unit v n)).mul s).div ((P.const T).sub (P.const S)) (distinct v)
  rw [source,correction]
  convert u using 1
  rw [coeff]
  ring

include n in
theorem scaled : TurnFlat.Flat P z uz u₀ := by
  have r:= ((TurnFlat.Flat.const P z u₀).add
      (TurnFlat.Flat.small v.data (source_at v n).reg)).add
      ((TurnFlat.Flat.const P z (slope T S)).mul (TurnFlat.Flat.of_jet v.data (TurnJet.Jet.cube v.data)))
  rw [←transport v,add_zero,mul_zero,add_zero] at r
  exact r

include n in
theorem rate :
    TurnFlat.Flat P z pt (-3) := by
  have s:=scaled v n
  have k:=(s.deriv v.data).div s v.data (polar_ne v)
  have j:=k.sub (TurnFlat.Flat.const P z 3)
  change TurnFlat.Flat P z (ratio Hz uz-P.i 3) (0/u₀-3) at j
  simpa only [TurnTwin.rate v,map_ofNat,add_sub_cancel_left,zero_div,zero_sub] using j

end
end Three.TurnStart
