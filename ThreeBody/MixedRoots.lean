module

public import ThreeBody.ExactSign
public import ThreeBody.SharpLaunch

/-! # Exact comparison with the shape-dependent bound -/
@[expose] public section
open Real
namespace ThreeBody.Exact

/-- Additional square root for the shape, multiplied by the size term. -/
def mixed (t a b c d g x y z u w : ℚ) : Bool :=
  let C := ((((rational.extend x).extend y).extend z).extend u).extend w
  let term (r : ℚ) := (((r,0),(0,0)),((0,0),(0,0)))
  C.neg (((((t,a),(b,0)),((c,0),(0,0))),term 0),(term d,term g))

theorem mixed_iff (t a b c d g : ℚ) {x y z u w : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    mixed t a b c d g x y z u w = true ↔
      (t:ℝ)+a*√x+b*√y+c*√z+(d+g*√u)*√w < 0 := by
  have H := ((((rational_correct.extend hx).extend hy).extend hz).extend hu).extend hw
  unfold mixed
  rw [H.neg]
  simp [value]

/-- Rational coefficients for the basis 1, √u where u is the shape deficit. -/
def basic (u r : ℚ) := (9*(4+u)/(2*(4-u)^2*r)-(1+4*r))/(1+2*r)
def extra (u r : ℚ) := -18/((4-u)^2*r*(1+2*r))

lemma multiplier_formula {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    Round.multiplier a = 9*(4+(1-a)-4*√(1-a))/(2*(4-(1-a))^2) := by
  have hh := sqrt_nonneg (1-a)
  have hq := sq_sqrt (sub_nonneg.mpr hb)
  have he : (2+√(1-a))^2*(4+(1-a)-4*√(1-a)) = (4-(1-a))^2 := by
    linear_combination (1-a-4*√(1-a)-12)*hq
  have hd : 0 < 4-(1-a) := by linarith only [ha]
  rw [Round.multiplier,Round.cap]
  field_simp
  linarith only [he]

theorem demand_formula {u r : ℚ} (hr : 0 < r) {a : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ 1) (hu : (u:ℝ) = 1-a) :
    (basic u r:ℝ)+extra u r*√u = Round.demand a r := by
  have hd : 0 < 4-(1-a) := by linarith only [ha]
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  unfold basic extra
  push_cast
  rw [hu,Round.demand,multiplier_formula ha hb]
  field_simp
  ring

end ThreeBody.Exact
