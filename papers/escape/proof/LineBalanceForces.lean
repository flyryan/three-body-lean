import LineLaunchFinal

/-! The adjacent gaps, their angular acceleration and the real Euler root. -/
namespace Three.LineBalance
noncomputable section
open Polynomial
variable {a b c t q : ℝ}


def Δ {L : Type*} [Field L] (s : L) := 1/s^2 - 1/(1+s)^2

def first {L : Type*} [Field L] (a b c s : L) := -(a+b)+c*Δ s

def second {L : Type*} [Field L] (a b c s : L) := a-(b+c)/s^2-a/(1+s)^2

def turn {L : Type*} [Field L] (a b c s : L) := second a b c s - s*first a b c s

def slope {L : Type*} [Field L] (a b c s : L) :=
  (a+b)+c*Δ s+2*(b+c)/s^3+2*(a+c)/(1+s)^3

structure Root (a b c t : ℝ) : Prop where
  left : 0 < a
  middle : 0 < b
  right : 0 < c
  ratio : 0 < t
  central : turn a b c t = 0

theorem delta_pos (ht : 0 < t) : 0 < Δ t := by
  unfold Δ
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by nlinarith))

theorem Root.attract (r : Root a b c t) : first a b c t < 0 := by
  have e := r.central
  unfold turn at e
  have hb := r.middle
  have hc := r.right
  have ha := r.left
  have ht := r.ratio
  have k : first a b c t + second a b c t = -(b+b/t^2+(a+c)/(1+t)^2) := by
    unfold first second Δ
    ring
  have k₁ : 0 < b+b/t^2+(a+c)/(1+t)^2 := by positivity
  by_contra! h
  linarith [mul_nonneg ht.le h]

theorem Root.steep (r : Root a b c t) : 0 < slope a b c t + 3*first a b c t := by
  have ha := r.left
  have hc := r.right
  have ht := r.ratio
  have d := delta_pos ht
  have e : 0 < 1-1/(1+t)^2 := sub_pos.mpr ((div_lt_iff₀ (by positivity : 0<(1+t)^2)).mpr
    (by nlinarith))
  have g : slope a b c t + 3*first a b c t + 2*turn a b c t/t =
      2*c*Δ t+2*a*(1-1/(1+t)^2)/t+2*(a+c)/(1+t)^3 := by
    unfold turn slope first second Δ
    field_simp
    ring
  rw [r.central, mul_zero,zero_div,add_zero] at g
  rw [g]
  positivity

theorem Root.no_high (r : Root a b c t) (hq : 1 ≤ q) :
    0 < slope a b c t * q^2 + (2+q)*first a b c t := by
  have hp := r.steep
  have hn := r.attract
  have hu : 0 ≤ 3*q^2-(2+q) := by nlinarith
  nlinarith [mul_nonneg hu (neg_pos.mpr hn).le,
    mul_pos hp (sq_pos_of_pos (show 0 < q by linarith))]

end
end Three.LineBalance
