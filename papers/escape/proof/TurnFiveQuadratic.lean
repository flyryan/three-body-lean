import TurnFiveRead

/-! Neither a fractional term nor a linear one can precede the two quadratic readings. -/
namespace Three.TurnFive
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
include v


def ax (e : K) := e/13-40/39
def byy (e : K) := (40-3*e)/26

omit v [CharZero E] [CharZero K] in
lemma initial (m : Value P x a) (n : Value P y a) :
    Value P (x-y) 0 := by simpa only [sub_self] using m.sub n

include g p k in
theorem second_order :
    Read P Hz (z^2) (xx) 2 (ax e) ∧ Read P Hz (z^2) (yy) 2 (byy e) := by
  have b₁ : Value P (8/3:E) (8/3:K):= by
    simpa only [map_div₀,map_ofNat] using P.const (8/3)
  have b₂ : Value P 5 (5:K) :=by simpa using P.nat 5
  obtain ⟨i,j,s,d⟩:=coefficients (n:=2) v.data (initial k b₁) (initial p b₂) (by
    intro W q i j lo hi _ r a b
    obtain ⟨u,f⟩:=read v g p k a b r
    rw [mul_zero,add_zero] at f
    exact trivial lo (by norm_num at hi; linarith) u f)
  norm_num at s d
  obtain ⟨u,f⟩:=read v g p k s d (TurnLeading.self (pow_ne_zero 2 v.data.nz) P)
  have ej : j=byy e := by rw [byy];linear_combination (45/104)*u -3/26*f
  have ei : i=ax e := by rw [ej,byy] at u;rw [ax];linear_combination -u/4
  exact ⟨ei ▸ s,ej ▸ d⟩

end
end Three.TurnFive
