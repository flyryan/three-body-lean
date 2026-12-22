import LockEven

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! Four summands of the mixed response. Here s is the variable, r its
signed radical and h the slope. Lower and upper case components are the
directions of the two derivatives. All four coefficients are constant. -/

def part (r x y z : E) := x/r + y/r^3 + z/r^5

def leaf (s r p q u v x b c d : E) := part r d
  (-(b*(s*u+v)+c*(s*p+q)+x*(p*u+q*v)))
  (3*x*(s*p+q)*(s*u+v))

def same (s r p q u v : E) := 6*q*v -
  leaf s r p q u v s (p-2*s*q) (u-2*s*v) (-2*(p*v+q*u)+6*s*q*v)

def dual (s r h C p q u v : E) :=
  mix s C h (p*u) (q*v) (p*v+q*u) +
  (-2*C*q*v+2*leaf s r (-p) (-q) (-u) (-v) (C*s-2*h)
    (2*h*q-C*p) (2*h*v-C*u) (2*(C*s-2*h)*q*v))

def east (s r h p q u v : E) :=
  leaf s r p q u v (1+h*s) (h*(p-s*q)) (h*(u-s*v))
    (h*(2*s*q*v-p*v-q*u))

def north (s r h p q : E) := (s*q-p)/r - (h-s)*(s*p+q)/r^3

def axis (s r h p q u v : E) :=
  (-2*h*q*v+east s r h p q u v)/(s-h) +
  ((h*p+q)*(-v+north s r h u v)+(h*u+v)*(-q+north s r h p q))/2/(s-h)^2 -
  ((h*p+q)*(h*u+v)*(-h+(1+h*s)/r))/(s-h)^3

def body (s r h p q u v A B C Z : E) :=
  A*same s r p q u v +
  B*dual s r h (1-h^2) p q u v +
  C*axis s r h p q u v +
  Z/(s-h)^4

omit [CharZero K] [CharZero E] in
lemma map_body (i : K →+* E) (s r h p q u v A B C Z : K) :
    i (body s r h p q u v A B C Z) =
    body (i s) (i r) (i h) (i p) (i q) (i u) (i v) (i A) (i B) (i C) (i Z) := by
  simp only [body,same,dual,axis,east,north,leaf,part,mix,grid,
    map_mul,map_neg,map_sub,map_add,map_pow,map_div₀,map_one,map_ofNat]

end
end Three.Locked
