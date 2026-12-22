import TurnFlatFinal

/-! Extract a regular forcing by removing the constant angular term. -/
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


def extra (z S : E) := S*(z^2-2)/(N z)^2
def correction (z S y d : E) := extra z S + (d+4*y)/2
def source (z T S u y d : E) := -1*u*correction z S y d/(T-S)
def slope (T S : K) := 1/(T-S)
def coeff (γ T S : K) := -1*polar T S*(-2*S+2*height γ T S)/(T-S)

omit [CharZero K] [CharZero E] in
lemma identity : tz=P.i (T-S)+z^2*extra z (P.i S) := by
  rw [spin,extra,map_sub]
  field_simp [v.state.nn]
  rw [N]
  ring

omit [CharZero K] in
theorem transport :
    uz=P.i u₀+z^2*source z (P.i T) (P.i S) uz bz (Hz bz)+P.i (slope T S)*z^3 := by
  have k:=turn v
  rw [identity v,map_sub] at k
  have d : P.i T-P.i S≠0:=by rw [←map_sub];exact (map_ne_zero_iff _ P.i.injective).mpr (distinct v)
  simp only [polar,source,correction,slope,map_div₀,map_one,map_neg,map_sub,map_ofNat]
  field_simp
  linear_combination 2*k

end
end Three.TurnStart
