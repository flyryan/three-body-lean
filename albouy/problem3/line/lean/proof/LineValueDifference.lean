import LineValueOrigin

/-! The divided difference of the torque at an Euler direction. -/
namespace Three.LineValue
noncomputable section
open ZPlane LogPole LinePole LineBalance
variable {K E : Type*} [Field K] [Field E] {s t a b c : E} {P : Point K E}


def line (s t : E) := 1/(s*t)
def square (s t : E) := (s+t)/(s*t)^2
def slopeBetween (a b c s t : E) :=
  (a+b)+c*(line s t-line (1+s) (1+t))+
    (b+c)*square s t+(a+c)*square (1+s) (1+t)

theorem single (hs : s≠0) (ht : t≠0) : (s-t)*line s t = 1/t-1/s := by
  unfold line
  field_simp

theorem double (hs : s≠0) (ht : t≠0) : (s-t)*square s t = 1/t^2-1/s^2 := by
  unfold square
  field_simp
  ring

theorem torque (a b c : E) (e : s≠0) (f : 1+s≠0) :
    turn a b c s =
    a+(a+b)*s-(b+c)/s^2-c/s-(a+c)/(1+s)^2+c/(1+s) := by
  unfold turn LineBalance.first LineBalance.second Δ
  field_simp
  ring

theorem increment (a b c : E) (hs : s≠0) (ht : t≠0)
    (us : 1+s≠0) (ut : 1+t≠0) :
    (s-t)*slopeBetween a b c s t = turn a b c s-turn a b c t := by
  rw [torque a b c hs us,torque a b c ht ut]
  unfold slopeBetween
  linear_combination c*(single hs ht)-c*(single us ut)+(b+c)*(double hs ht)+(a+c)*(double us ut)

theorem slope_eq (a b c s : E) : slopeBetween a b c s s = LineBalance.slope a b c s := by
  unfold slopeBetween line square LineBalance.slope Δ
  have h : ∀ x : E, (x+x)/(x*x)^2=2/x^3 := by
    intro x
    by_cases e : x=0
    · simp [e]
    field_simp
    ring
  rw [h,h]
  simp only [←sq]
  ring

end
end Three.LineValue
