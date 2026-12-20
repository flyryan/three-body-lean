import LineValueUnit

/-! The Euler and binary balances share one first-order system. -/
namespace Three.LineValue
noncomputable section
open ZPlane LogPole LinePole LineBalance
variable {K E : Type*} [Field K] [Field E] {P : Point K E} {H : E → E}
  {A B r C F d : E} {q c f n : K}


/-- H is the logarithmic derivative in a local coordinate. -/
structure Quiet (P : Point K E) (H : E → E) : Prop where
  law : Law H
  small : ∀ x ∈ P.S, Value P (H x) 0

/-- For d=2 take A/z and B/z². For d=−1 take z²A and zB. -/
structure Scale (H : E → E) (d A B r C F : E) : Prop where
  factor : A = r*B
  first : H A + (d-1)*A = C*r+F
  second : H B + d*B = 2*C-A

theorem Scale.eliminate (k : Scale H d A B r C F) (l : Law H) :
    (r*(r+1)-H r)*B = C*r-F := by
  have e := k.first
  rw [k.factor,prodD l] at e
  have g := k.second
  rw [k.factor] at g
  linear_combination -e + r*g

theorem Scale.value (k : Scale H d A B r C F) (l : Quiet P H)
    (sr : Value P r q) (nf : q*(q+1)≠0) (sc : Value P C c) (sf : Value P F f) :
    Value P B ((c*q-f)/(q*(q+1))) := by
  have g := (sr.mul (sr.add P.one)).sub (l.small r sr.reg)
  rw [sub_zero] at g
  exact g.reduce nf ((sc.mul sr).sub sf) (k.eliminate l.law)

theorem Scale.order (k : Scale H d A B r C F) (l : Quiet P H)
    (sr : Value P r q) (nf : q*(q+1)≠0) (sc : Value P C c) (sf : Value P F f)
    (sd : Value P d n) :
    (q+n)*(c*q-f) = 2*c*q*(q+1) := by
  have t := k.value l sr nf sc sf
  have eq := k.second
  rw [k.factor] at eq
  have s := (l.small B t.reg).add (sd.mul t)
  rw [eq,zero_add] at s
  have two : Value P 2 2 := by simpa only [one_add_one_eq_two] using P.one.add P.one
  have a := s.unique (((two.mul sc).sub (sr.mul t)))
  have h : (q+n)*((c*q-f)/(q*(q+1)))=2*c := by linear_combination a
  rw [←mul_div_assoc,div_eq_iff nf] at h
  linear_combination h

end
end Three.LineValue
