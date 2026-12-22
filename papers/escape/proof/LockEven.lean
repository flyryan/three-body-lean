import LockRegular

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! Polynomial reduction of the only mixed product that can have
an even residue at a branch point. The argument uses the three scalar
coordinates U = P p, V = Q q and W = P q + Q p. -/

def grid (s C H : E) := C*(1-s^2)+4*H*s

def mix (s C H U V W : E) :=
  (2*C*(U-s^2*V)+4*H*(2*s*V-W))/(s^2+1) -
  2*(U+V)*grid s C H/(s^2+1)^2 +
  4*(s^2*U+s*W+V)*grid s C H/(s^2+1)^3

def line (C H U V W : E) := C*(U+3*V) - 2*H*W
def skew (C H U V W : E) := C*(V-U) - 2*H*W
def turn (C H U V W : E) := 2*C*W + 4*H*(V-U)

def adjust (s u v : E) := ((s-s^3)*u+s^2*v)*((s^2+1)⁻¹)^2

omit [CharZero E] in
lemma adjustD (l : Law D) (f : D s=1) (n : s^2+1≠0) (h : D u=0) (j : D v=0) :
    D (adjust s u v)=((1-3*s^2)*u+2*s*v)/(s^2+1)^2 -
      4*s*((s-s^3)*u+s^2*v)/(s^2+1)^3 := by
  unfold adjust
  simp only [prodD l,l.add,l.sub,powerD l _ 1,powerD l _ 2,
    LineResidue.inv l n,h,j,f,l.one]
  field_simp
  ring

set_option maxHeartbeats 950000 in
omit [CharZero E] in
lemma mixD (l : Law D) (f : D s=1) (n : s^2+1≠0) (C H U V W : E)
    (h : D (skew C H U V W)=0) (j : D (turn C H U V W)=0) :
    mix s C H U V W =
     (8*H*V*s+line C H U V W)/(s^2+1)-2*C*V+
     D (adjust s (skew C H U V W) (turn C H U V W)) := by
  rw [adjustD l f n h j]
  unfold mix grid skew turn line
  field_simp
  ring

end
end Three.Locked
