import TurnOddDerivative

/-! Read the cubic terms of the inertia factor and energy numerator. -/
namespace Three.TurnOdd
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}
open TurnZero TurnRoots TurnDiff TurnFlat
open TurnStart
local notation "Hz" => logD D z
local notation "pt" => ratio (logD D z) w
local notation "tz" => spin (P.i T) (P.i S) z
local notation "uz" => U z w
local notation "bz" => B z b
local notation "u₀" => polar T S
local notation "b₀" => height γ T S
variable (v : Near P D z w b e γ T S h) (n : w∉P.S)
include v n


theorem metric_three :
    Odd P z (metric (P.i γ) z pt) (-(γ-1)*9) (-(γ-1)*9/4) := by
  have s:=Odd.square P z
  have m:=factor (P:=P) (z:=z)
  have p:=Odd.ofJet (rate v n)
  have u:=v.data
  have k:=s.add ((Odd.const P z γ).sub (Odd.const P z 1))
  have a:=(((k.mul m u).mul (p.sq u) u).sub
      ((((Odd.const P z 2).mul s u).mul m u).mul p u)).add (s.sq u)
  simp only [map_one,map_ofNat,←pow_mul,show (2:ℕ)*2=4 by decide] at a
  rw [metric]
  convert a using 1 <;> ring

theorem numerator :
    Odd P z (bz*metric (P.i γ) z pt) (-(γ*T-S)) (2*γ/u₀) := by
  have u:=v.data
  have m:=factor (P:=P) (z:=z)
  have f:=Odd.ofJet (polar_jet v n)
  have n₀:=polar_ne v
  have c:=((Odd.const P z γ).mul (Odd.const P z T) u).add
      ((Odd.const P z S).div m u (by norm_num))
  have t:=Odd.ofJet (TurnJet.Jet.cube u)
  have a:=((Odd.const P z h).mul (t.sq u) u).div (f.sq u) u (pow_ne_zero 2 n₀)
  have b₁:=(t.add ((Odd.const P z e).mul (Odd.square P z) u)).div f u n₀
  have k:=(((Odd.const P z 2).mul (Odd.const P z γ) u).mul (a.add b₁) u).sub c
  simp only [map_ofNat,←pow_mul,show (3:ℕ)*2=6 by decide] at k
  rw [pole_energy v,cost]
  convert k using 1 <;> ring

end
end Three.TurnOdd
