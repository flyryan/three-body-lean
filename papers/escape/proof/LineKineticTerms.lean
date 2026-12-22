import LineChartFinal

/-! Three scalar force sums in complex position and velocity coordinates -/
namespace Three.LineKinetic
noncomputable section
open ZPlane LinePole LineTriple LineChart LineMinimal Polynomial
variable {K E L : Type*} [Field K] [Field E] [Field L] {j : ℂ →+* L} {x z p q : L} {F : L → L} {A B R : Ray ℂ} {a w b : ℂ} {r s t : ℝ}


def value (j : ℂ →+* L) (x z : L) (A : Ray ℂ) := j A.r*(x-j A.a*z)⁻¹
def dx (j : ℂ →+* L) (x z : L) (A : Ray ℂ) := -(j A.r*(x-j A.a*z)⁻¹^2)
def dz (j : ℂ →+* L) (x z : L) (A : Ray ℂ) := j A.a*j A.r*(x-j A.a*z)⁻¹^2

structure Laws (j : ℂ →+* L) (x z p q : L) (F : L → L) (b : ℂ) (A B R : Ray ℂ) : Prop where
  law : Law F
  fixed : ∀ c, F (j c) = 0
  xdot : F x = 2*p
  zdot : F z = 2*q
  energy : p*q = j b + value j x z A + value j x z B + value j x z R
  pdot : F p = 2*(dz j x z A + dz j x z B + dz j x z R)
  qdot : F q = 2*(dx j x z A + dx j x z B + dx j x z R)

def time (F : L → L) (q : L) (u : L) := (2*q)⁻¹*F u

variable [CharZero L] (d : Laws j x z p q F b A B R)
include d
omit [CharZero L] in
lemma Laws.time_law : Law (time F q) := d.law.scale _

omit [CharZero L] in
lemma Laws.constant (c : ℂ) : time F q (j c) = 0 := by rw [time,d.fixed,mul_zero]

lemma Laws.second (u : q ≠ 0) : time F q z = 1 := by
  rw [time,d.zdot,inv_mul_cancel₀ (mul_ne_zero (by norm_num) u)]

lemma Laws.first (u : q ≠ 0) : time F q x = p/q := by
  rw [time,d.xdot]
  field_simp

end
end Three.LineKinetic
