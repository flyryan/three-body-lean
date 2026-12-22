import TurnFifthSource

/-! The fifth coefficient of the pole with an unspecified fourth coefficient. -/
namespace Three.TurnFifth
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
open TurnStart
include v


include n in
theorem source_odd :
    TurnOdd.Odd P z (source z (P.i T) (P.i S) uz bz (Hz bz))
      (coeff γ T S) (fifth_term γ T S) := by
  have l:=TurnOdd.Odd.ofJet (polar_jet v n)
  have s:=(((TurnOdd.Odd.const P z (-1)).mul l v.data).mul (corr v n) v.data).div
    (TurnOdd.Odd.const P z (T-S)) v.data (distinct v)
  simp only [map_neg,map_one,map_sub,zero_mul,zero_add,mul_zero,sub_zero] at s
  rw [TurnStart.source,coeff,fifth_term]
  convert s using 1
  ring

include n in
theorem fifth :
    ∃ f : K, Value P ((uz-P.i u₀-P.i (coeff γ T S)*z^2-
      P.i (TurnStart.slope T S)*z^3-P.i f*z^4)/z^5) (fifth_term γ T S) := by
  obtain ⟨i,g⟩:=(source_odd v n).get
  exact ⟨i,TurnFlat.fifth v.data g (transport v)⟩

end
end Three.TurnFifth
