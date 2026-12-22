import TurnCubicShift

/-! The same linear part with a cubic forcing vector. -/
namespace Three.TurnCubic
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
  (g : Value P w 0) (p : Value P (ratio (logD D z) w) 5) (k : Value P (L z w b) (8/3))
local notation "xx" => Atz - 8/3
local notation "yy" => pt - 5
open TurnFive
local notation "u₁" => (xx) - P.i (ax e)*z^2
local notation "u₂" => (yy) - P.i (byy e)*z^2
include v


include g p k in
theorem system (s : Read P Hz W (u₁) l i) (d : Read P Hz W (u₂) l j)
    (r : Value P (z^3/W) o) :
    l*i=6*i+8/3*j+2*o ∧ -8/3*(l*j)=40/3*j+15*i+5*o := by
  have t:=(first_force v g p k).mul r
  have u:=(second_force v g p k).mul r
  have h₀ (u : E) : u/z^3*(z^3/W)=u/W := by field_simp [v.data.nz]
  rw [h₀,←shift₁ v] at t
  rw [h₀,←shift₂ v] at u
  have eight : Value P 8 (8:K):=by simpa using P.nat 8
  have three : Value P 3 (3:K):=by simpa using P.nat 3
  have six : Value P 6 (6:K):=by simpa using P.nat 6
  have fifteen : Value P 15 (15:K):=by simpa using P.nat 15
  have forty : Value P 40 (40:K):=by simpa using P.nat 40
  have q₁:=(s.dot.sub (six.mul s.val)).sub ((eight.div three (by norm_num)).mul d.val)
  have q₂:=(((eight.neg.div three (by norm_num)).mul d.dot).sub
    ((forty.div three (by norm_num)).mul d.val)).sub (fifteen.mul s.val)
  simp only [←mul_div_assoc,←sub_div] at q₁ q₂
  constructor
  · linear_combination q₁.unique t
  · linear_combination q₂.unique u

end
end Three.TurnCubic
