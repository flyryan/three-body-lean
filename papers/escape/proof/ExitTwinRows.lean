import ExitPairFinal

/-! Two signed heights with a common distance quadratic, after scaling to unit height. -/
namespace Three.ExitTwin
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitQuartic ExitHermite ExitPair
variable {K E : Type} [Field K] [Field E] [CharZero K]
  {D : E → E} {s X Y : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h u v w c q m x y z : K}
  {A B n : K}


def I (b h : K) := ((1+b)^2+h^2)/4
def J (b h : K) := ((1-b)^2+h^2)/4
def last (b h x y : K) := I b h*x+J b h*y
def coeff (b h : K) := 4*b*I b h*J b h

def first (b h m x y : K) :=
  row 1 b h (-(1+b)/2) (-h/2) m x (last b h x y) (-2*I b h*x/b)

def second (b h n x y : K) :=
  row (-1) b h (-(1-b)/2) (h/2) n (-y) (last b h x y) (2*J b h*y/b)

theorem nonzero (d : sep 1 b h) : coeff b h≠0 := by
  have r:=mul_ne_zero_iff.mp d.2.2
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) d.2.1) (div_ne_zero r.2 (by norm_num)))
    (div_ne_zero r.1 (by norm_num))

lemma first_plus (e : b≠0) (h m x y : K) :
    test 1 b h (first b h m x y)=coeff b h*(2*x) := by
  rw [first,projection,coeff,I,J]
  field_simp

lemma second_minus (e : b≠0) (h n x y : K) :
    test (-1) b h (second b h n x y)=coeff b h*(2*y) := by
  rw [second,projection,coeff,I,J]
  field_simp
  ring

lemma first_minus (e : b≠0) (h m x y : K) :
    test (-1) b h (first b h m x y)=coeff b h*(y-x) := by
  simp [test,first,row,coeff,last,I,J]
  field_simp
  ring

lemma second_plus (e : b≠0) (h n x y : K) :
    test 1 b h (second b h n x y)=coeff b h*(x-y) := by
  simp [test,second,row,coeff,last,I,J]
  field_simp
  ring

end
end Three.ExitTwin
