import LineBinaryOperator

/-! Linearization at a trial polynomial, with no choice of a power-series parameter. -/
namespace Three.LineBinary
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z A L r C f Q : E} {d q : K}
  {T W R : E} {l v : K} {m : ℕ} {ρ : ℚ}


def chi (d l q : K) := l*(q^2-3*q+4)+d*(q-1)-4*d

def weight (H : E → E) (C Q L T R : E) :=
  L*(H R+R^2-3*R+2)+(H (H T)-3*H T+2*T)-C*(R-1)-Q

omit [CharZero E] in
theorem difference (a : Law H) (t : L-T ≠ 0) :
    op H C Q L - op H C Q T =
      (L-T)*weight H C Q L T (ratio H (L-T)) := by
  let R := ratio H (L-T)
  have e : H (L-T)=R*(L-T) := (div_mul_cancel₀ _ t).symm
  have j := congrArg H e
  conv_rhs at j => rw [prodD a,e]
  rw [a.sub,a.sub] at j
  rw [a.sub] at e
  change op H C Q L - op H C Q T = (L-T)*weight H C Q L T R
  unfold op weight
  linear_combination L*j - (3*L+C)*e

omit [CharZero K] [CharZero E] in
theorem weight_at (u : Quiet P H) (c : Value P C (-d)) (g : Value P Q (4*d))
    (b : Value P L l) (f : Value P T l) (h : Value P R q) :
    Value P (weight H C Q L T R) (chi d l q) := by
  have n : Value P 3 3 := by simpa using P.nat 3
  have w := u.small T f.reg
  have j := b.mul ((((u.small R h.reg).add (h.pow 2)).sub (n.mul h)).add (two P))
  have a := ((u.small _ w.reg).sub (n.mul w)).add ((two P).mul f)
  convert (((j.add a).sub (c.mul (h.sub P.one))).sub g) using 1
  · rfl
  unfold chi
  ring

end
end Three.LineBinary
