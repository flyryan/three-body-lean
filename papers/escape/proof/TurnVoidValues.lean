import TurnVoidRows

/-! Leading values in the common system for the hypothetical zero. -/
namespace Three.TurnVoid
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
  {W : E} {i j l : K}
open TurnBack TurnLimit TurnProduct TurnLeading TurnFlat
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "wt" => w/z^2
local notation "at₁" => b*w
local notation "X" => (b*w-1/2)
local notation "Y" => (pt-2)
local notation "D₀" => supply z (P.i T) (P.i S) w
local notation "d₀" => (8*z + spinBack z (P.i T) (P.i S)*wt)
local notation "G₀" => (at₁*(pt^2+2*pt)-pt*D₀-pt*d₀+P.i e*z-P.i T*wt)
include v


theorem normalized (p : Value P pt 2) :
    ∃ a, a≠0 ∧ Value P wt a := by
  have t : Value P (ratio H wt) ((0:ℚ):K) := by
    simpa using TurnOrder.compare v.data.law v.nw (pow_ne_zero 2 v.data.nz)
      p (TurnLeading.powers v.data 2).rate
  obtain ⟨c,g,h⟩:=invertible v.data t (div_ne_zero v.nw (pow_ne_zero 2 v.data.nz)) rfl
  exact ⟨c,h,g⟩

omit [CharZero K] [CharZero E] in
theorem d_at (w₀ : Value P wt a) : Value P d₀ (T*a) := by
  have n : Value P 8 (8:K):=by simpa using P.nat 8
  simpa using (n.mul v.data.vanish).add ((spin_at v).mul w₀)

omit [CharZero K] [CharZero E] in
theorem force_at (w₀ : Value P wt a) : Value P D₀ 1 := by
  rw [source_row v]
  simpa using P.one.sub ((d_at v w₀).mul (v.data.vanish.pow 2))

omit [CharZero E] in
theorem g_at (p : Value P pt 2) (u : Value P at₁ (1/2)) (w₀ : Value P wt a) :
    Value P G₀ (2-3*T*a) := by
  have n : Value P 2 (2:K):=by simpa using P.nat 2
  have j:=(((u.mul ((p.pow 2).add (n.mul p))).sub (p.mul (force_at v w₀))).sub
    (p.mul (d_at v w₀))).add ((P.const e).mul v.data.vanish)
  convert j.sub ((P.const T).mul w₀) using 1
  ring

end
end Three.TurnVoid
