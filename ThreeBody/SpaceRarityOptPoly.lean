module

public import ThreeBody.SpaceRarityOptMultiply

/-! # The constraint, its supports, and changes of normal -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Opt
open Rarity.Arc

def lengthPoly (t d : Expr) := 4*d-3*t
def denomPoly (t d : Expr) := 2268-450*t-50000*t*t+52500*d*t*t

def firstPoly (r t d : Expr) :=
  63-63*r-(4215+375*r)*t+((525*r+7575)*d-7500*t)*t+4500*d*t*t

def otherPoly (r t d : Expr) := 2575+125*r-((525*r+7575)*d+7500*t)+18000*d*t

def expanded (A N Z t d : Expr) :=
  (d*(-1464120*t-44982)+t*(772632-233730*t))*Z*Z+
  N*((d*t*(2969400*t-1095444)+t*(t*(4953900*t-6181056)+227850)+113460)*Z+
    N*(d*t*t*(1834560*t-3100230)+t*(t*(t*(11589480-8965530*t)-379750)-257055)))+
  A*((d*(28224000*t-1095444)+t*(-4454100*t-6181056))*Z+
    N*(d*t*(27756540-78233400*t)+t*(t*(6923700*t+23178960)-1139250)-257055)+
    A*(d*(-23020200*t-3100230)+t*(11589480-12634650*t)))

def constraint (r t d : Expr) :=
  let L := lengthPoly t d
  let N := otherPoly r t d
  278784*firstPoly r t d*t*(L*L*L)*denomPoly t d - 25*(N*r*(N*r))

def support (r w t d : Expr) :=
  let L := lengthPoly t d
  let N := otherPoly r t d
  let Z := denomPoly t d
  11616*L*expanded (firstPoly r t d) N Z t d-
    5*7082460*(d-t)*r*(11+r)*(3*w*N-w*w*w*L*Z)*Z

def correction (r w t d : Expr) :=
  let Z := denomPoly t d
  5*7082460*(d-t)*r*(11+r)*Z*(3*(w*w*lengthPoly t d*Z-otherPoly r t d))

def eqn : Expr := constraint .mean .time .angle
def env : Expr := support .mean .share .time .angle
def change : Expr := correction .mean .share .time .angle

lemma eqn_value (r w t d : ℝ) : eqn.scalar r w t d=firstForm r t d := by
  simp only [firstForm,pow_succ,pow_zero,one_mul]
  rfl

lemma env_value (r w t d : ℝ) : env.scalar r w t d=secondForm r w t d := by
  simp only [secondForm,pow_succ,pow_zero,one_mul]
  rfl

lemma change_value (r w t d : ℝ) : change.scalar r w t d=
    5*7082460*(d-t)*r*(11+r)*divisor t d*
      (3*(w*w*span t d*divisor t d-weight r t d)) := by rfl

lemma change_lower {r w t d z : ℝ} (h : Hot t d) (hr : 0≤r) (hw : 0≤w) (hz : 0≤z) :
    secondForm r w t d + change.scalar r w t d*(z-w) ≤ secondForm r z t d := by
  rw [change_value]
  have hd := sub_pos.mpr h.le
  have hl := span_pos h
  have hD := divisor_pos h
  have hp : 0≤5*7082460*(d-t)*r*(11+r)*(divisor t d)^2*span t d*
      (z-w)^2*(z+2*w) := by positivity
  unfold secondForm
  linear_combination hp

end Opt

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
