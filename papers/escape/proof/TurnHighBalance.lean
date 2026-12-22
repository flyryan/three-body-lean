import TurnHighLevel

/-! Energy excludes every pole order above four. -/
namespace Three.TurnHigh
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "iv" => (z^4*w)⁻¹
local notation "bt" => b/z^4
include v


omit [CharZero K] [CharZero E] in
theorem source_at (u : Value P iv a) :
    Value P (source z (P.i e) (P.i γ) (P.i S) (P.i h) iv) (-S) := by
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have j:=v.data.vanish
  simpa [source] using ((((two.mul (P.const γ)).mul (j.pow 2)).mul
    ((((P.const h).mul (j.pow 4)).mul (u.pow 2)).add
      ((P.one.add ((P.const e).mul j)).mul u)))).sub
        ((P.const S).div (band_at v) one_ne_zero)

theorem balance (t : T=0) (p : Value P pt (q:K)) (l : q≤ -4) (u : Value P iv a) :
    Value P bt (-(a+S)) ∧ (a+S)*((q:K)+1)^2=S := by
  have g : (q:K)+1≠0:=by exact_mod_cast (show q+1≠0 by linarith)
  have k:=(mass_at v p).reduce (pow_ne_zero _ g) (source_at v u) (by rw [mul_comm,level v t])
  have n : Value P 2 (2:K):=by simpa using P.nat 2
  have r:=(v.data.quiet.small _ k.reg).add (n.mul k)
  rw [speed v t] at r
  have e : -S/((q:K)+1)^2= -(a+S):=by linear_combination (r.unique (n.neg.mul (influx_at v u)))/2
  rw [e] at k
  exact ⟨k,by linear_combination (div_eq_iff (pow_ne_zero 2 g)).mp e⟩

end
end Three.TurnHigh
