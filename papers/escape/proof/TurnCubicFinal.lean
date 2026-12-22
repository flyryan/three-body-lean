import TurnCubicRows

/-! The cubic coefficients at a zero of order five. -/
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
theorem third_order :
    Read P Hz (z^3) (u₁) 3 (-11/9) ∧ Read P Hz (z^3) (u₂) 3 (5/8) := by
  have d:=v.data.vanish.pow 2
  have f : Value P (8/3:E) (8/3:K):=by simpa only [map_div₀,map_ofNat] using P.const (8/3)
  have n : Value P 5 (5:K):=by simpa using P.nat 5
  have x₀:= (initial k f).sub ((P.const (ax e)).mul d)
  have y₀:= (initial p n).sub ((P.const (byy e)).mul d)
  simp only [zero_pow (by decide : 2≠0),mul_zero,sub_zero] at x₀ y₀
  obtain ⟨i,j,s,t⟩:=coefficients (n:=3) v.data x₀ y₀ (by
    intro W q i j lo hi _ r a b
    obtain ⟨f,g⟩:=system v g p k a b r
    rw [mul_zero,add_zero] at f g
    exact TurnFive.trivial lo (by simpa using hi) f g)
  norm_num at s t
  obtain ⟨u,f⟩:=system v g p k s t (TurnLeading.self (pow_ne_zero 3 v.data.nz) P)
  have ej : j=5/8 := by linear_combination (5*u-f)/8
  have ei : i= -11/9 := by rw [ej] at u;linear_combination -u/3
  exact ⟨ei ▸ s,ej ▸ t⟩

end
end Three.TurnCubic
