import TurnStartScaled

/-! Eliminate any linear term in the scaled angular quantity. -/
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
lemma square : TurnFlat.Flat P z (z^2) 0 :=
  TurnFlat.Flat.of_jet v.data (TurnJet.Jet.sq P z)

omit [CharZero K] [CharZero E] in
lemma normal : TurnFlat.Flat P z (N z) (-1) := by
  simpa only [N,map_one,zero_sub] using (square v).sub (TurnFlat.Flat.const P z 1)

include n in
lemma flat_metric :
    TurnFlat.Flat P z (metric (P.i γ) z pt) (-(γ-1)*(-3)^2) := by
  have s:=square v
  have m:=normal v
  have p:=rate v n
  have k:=s.add ((TurnFlat.Flat.const P z γ).sub (TurnFlat.Flat.const P z 1))
  have f:=(((k.mul m).mul p.sq).sub
    ((((TurnFlat.Flat.const P z 2).mul s).mul m).mul p)).add s.sq
  simpa [map_ofNat,metric,←pow_mul] using f

include n in
theorem height_flat : TurnFlat.Flat P z bz b₀ := by
  have d:=v.data
  have f:=scaled v n
  have n₀:=polar_ne v
  have c:=((TurnFlat.Flat.const P z γ).mul (TurnFlat.Flat.const P z T)).add
    ((TurnFlat.Flat.const P z S).div (normal v) d (by simp))
  have l:=TurnFlat.Flat.of_jet d (TurnJet.Jet.cube d)
  have t:= ((TurnFlat.Flat.const P z h).mul l.sq).div f.sq d (pow_ne_zero 2 n₀)
  have u:=(l.add ((TurnFlat.Flat.const P z e).mul (square v))).div f d n₀
  have j:=(((TurnFlat.Flat.const P z 2).mul (TurnFlat.Flat.const P z γ)).mul (t.add u)).sub c
  have m:=flat_metric v n
  have r:=mul_ne_zero (neg_ne_zero.mpr v.gap) (by norm_num : (-3:K)^2≠0)
  have b₁:=j.div m d r
  simp only [map_ofNat,←pow_mul,show (3:ℕ)*2=6 by decide,←show cost (P.i γ) (P.i T) (P.i S) z=P.i γ*P.i T+P.i S/N z from rfl] at b₁
  rw [←pole_energy v,mul_div_cancel_right₀ _ ((m.value d).ne r)] at b₁
  convert b₁ using 1
  simp only [height,zero_pow (by decide : 2≠0),mul_zero,zero_div,zero_add,div_neg,div_one,
    ←sub_eq_add_neg,zero_sub,neg_mul]
  ring

end
end Three.TurnStart
