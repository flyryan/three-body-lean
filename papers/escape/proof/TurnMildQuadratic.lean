import TurnMildEquation

/-! The root five halves does not obstruct the quadratic reading. -/
namespace Three.TurnMild
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway TurnZero TurnRoots TurnLeading
variable {W : E} {i j l o : K}
local notation "Hz" => logD D z
local notation "pt" => ratio (logD D z) w
local notation "Atz" => L z w b
local notation "tz" => spin (P.i T) (P.i S) z
variable (v : Near P D z w b e γ T S h)
  (g : Value P w a) (p : Value P (ratio (logD D z) w) 0) (k : Value P (L z w b) 16)
include v g p k


theorem quadratic : Read P Hz (z^2) pt 2 (e/8) := by
  have t:=TurnLeading.coefficient (n:=2) v.data p (by
    intro W q lo hi _ h g₁
    have k₁:=rate v g p k g₁ h
    have f : (2:K)*q=5 := by linear_combination -k₁/8
    have j : (2:ℚ)*q=5 := by exact_mod_cast f
    norm_num at hi
    linarith)
  obtain ⟨i,r⟩:=t
  norm_num at r
  have j:=rate v g p k r (TurnLeading.self (pow_ne_zero 2 v.data.nz) P)
  have l : i=e/8:= by linear_combination j/8
  exact l ▸ r

theorem size_deriv : Value P (Hz w/z^2) (e/8*a) := by
  have t:=(quadratic v g p k).val.mul g
  rw [div_mul_eq_mul_div,ratio,div_mul_cancel₀ _ v.state.nw] at t
  exact t

end
end Three.TurnMild
