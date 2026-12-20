import LineMomentNormalize
import LineWallMoments

/-! Incompatibility of the three binary tables at every nondegenerate harmonic mass triple. -/
namespace Three.LineMoment
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineWall
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {P : LineValue.Point K E} {H : E → E} {z : E} {n : ℕ} {B : Fin (n+1) → E} {a b c d e f : K}


variable {P' P'' : LineValue.Point K E} {H' H'' : E → E}
    {z' z'' : E} {B' B'' : Fin (n+1) → E}

theorem conflict (s : Near P H z B a b c d e f)
    (l : Near P' H' z' B' c b a f e d)
    (o : Outer P'' H'' z'' B'' a b c (d-e+f) (e-2*f) f)
    (ha : a≠0) (hb : b≠0) (hab : a+b≠0) (hac : a+c≠0) (hbc : b+c≠0)
    (h : a+b+c≠0) (balance : b*(a+c)=a*c) : False := by
  have r := s.relation hbc balance
  have t := l.relation (by rwa [add_comm]) (by rw [add_comm c,mul_comm c,balance])
  have t' : (a+b)*e-2*a*f=16*(a+b)^2*(a+b+c) := by
    linear_combination t
  have w := o.relation hac balance
  have eq := equal_mass r t' w hb h
  subst c
  have u : b=a/2 := by
    apply mul_left_cancel₀ ha
    linear_combination balance/2
  subst b
  obtain ⟨i,j⟩ := (side s ha).relation
  have k := (side l ha).relation
  have m := (far o ha).relation
  apply impossible i j k.1
  linear_combination m

end
end Three.LineMoment
