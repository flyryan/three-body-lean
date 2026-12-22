import RatioConflictTest

/-! The two quadratic restrictions have no simultaneous solution. -/
namespace Three.RatioConflict
noncomputable section
open Polynomial RatioLocal
variable {E : Type*} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r α β γ p q h t : E} {A B C U L M N P Q R V W : E} {g : Clock D s}


theorem impossible (u : at0 g L (60*b)) (v : at0 g M (12*b*a)) (w : at0 g N (3*b*a^2))
    (j : at0 g A a) (k : at0 g B (-2)) (ha : a≠0) (hb : b≠0)
    (e : D V=A+B*V) (i : L*V^2+M*V+N=0) : False := by
  have t : at0 g (2:E) 2:=by simpa using at0.nat g 2
  have p:=u.diff.add ((t.mul k).mul u)
  have q:=(v.diff.add ((t.mul j).mul u)).add (k.mul v)
  have r:=w.diff.add (j.mul v)
  have l:=(value u v w p q r).zero (eliminated i (move g.law e i))
  have n : (199065600:E)*b^5*a^4=0:=by
    unfold obstruction at l
    convert l using 1
    ring
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)) (pow_ne_zero _ ha)) n

end
end Three.RatioConflict
