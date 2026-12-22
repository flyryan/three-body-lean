import TurnFourthTest

/-! No fractional or linear correction survives the fourth-order balance. -/
namespace Three.TurnFourth
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
  {W : E} {i j l : K}
open TurnBack TurnLimit TurnHigh TurnLeading TurnFlat
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "iv" => (z^4*w)⁻¹
local notation "bt" => b/z^4
local notation "mc" => mass z (P.i γ) (ratio H w)
include v


omit v [CharZero E] in
theorem invert (n : c≠0) (lo : 0<q) (hi : q≤1) (k : (q:K)*i= -(j*(8*c)))
    (r : ((q:K)+2)*c*j= -3*i) : i=0 ∧ j=0 := by
  have y : (q:K)*((q:K)+2)-24≠0:=by
    exact_mod_cast (show q*(q+2)-24≠0 by nlinarith)
  have j₀ : j=0:=by
    refine (mul_eq_zero.mp (show c*j=0 from ?_)).resolve_left n
    refine (mul_eq_zero.mp (show ((q:K)*((q:K)+2)-24)*(c*j)=0 from ?_)).resolve_left y
    linear_combination (q:K)*r-3*k
  subst j
  exact ⟨by linear_combination r/3,rfl⟩

theorem first (t : T=0) (p : Value P pt (-4)) :
    Value P ((pt+4)/z) 0 := by
  have n : S≠0:=by
    rcases v.axis with k|k
    · exact (k.1 t).elim
    · exact k.2
  obtain ⟨_,u,_⟩:=high v t (q:= -4) (by simpa using p) le_rfl
  let c:= -S/9
  have f : Value P (iv-P.i (8*c)) 0:=by
    rw [show 8*c= -8*S/9 by unfold c;ring]
    simpa using u.sub (P.const (-8*S/9))
  have r : Value P (pt+4) 0:=by simpa using p.add (P.nat 4)
  refine (through v.data f r ?_).2
  intro W q i j lo hi g o x y
  have a : Value P iv (8*c):=by rw [show 8*c= -8*S/9 by unfold c;ring];exact u
  exact invert (c:=c) (div_ne_zero (neg_ne_zero.mpr n) (by norm_num)) lo hi
    (first_row v a x y.val)
    (second_row v t p a (by unfold c;ring) rfl o g x.val y.val)

end
end Three.TurnFourth
