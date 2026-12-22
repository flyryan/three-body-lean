import TurnLeadingFinal

/-! Scalar leading equation for a bounded nonzero inverse size. -/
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


omit [CharZero K] in
theorem rate (s : Read P Hz W pt l i) (u : Value P (z^2/W) j) :
    -16*(l*i)= -40*i+e*j := by
  have m:=TurnZero.gap v
  have r:=k.mul m
  have t:=((k.mul ((m.mul (p.sub P.one)).add P.one)).add
    (m.mul (quiet_torque v g.reg))).neg
  have d:=(P.const e).add ((v.data.vanish.pow 3).mul (P.one.sub ((P.const T).mul g)))
  have f:=TurnLeading.scalar s u r t d (by
    have h₀:=TurnZero.second v
    simp only [kinetic,U] at h₀ ⊢
    linear_combination h₀)
  norm_num at f
  linear_combination f

end
end Three.TurnMild
