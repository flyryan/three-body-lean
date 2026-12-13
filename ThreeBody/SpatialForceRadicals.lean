module

public import ThreeBody.SpatialRadialInterval
public import ThreeBody.SpatialExactWindow
public import ThreeBody.ExactRadial

/-! # A rational test for a linear combination of three Newtonian pulls -/
@[expose] public section
open Set Real
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Space.Horizon.RadialTime

variable {p : Parameters} {Q V : Triple 3} {A B C J : Vec 3}

/-- A rational center, component by component. -/
def bary (p : Parameters) (Q : Triple 3) : Vec 3 :=
  p.total⁻¹ • (p.a • Q.1 + p.b • Q.2.1 + p.c • Q.2.2)

lemma bary_cast (p : Parameters) (Q : Triple 3) :
    point (p.bary Q) = p.real.center (embed Q) := by
  ext i
  simp [bary,point,embed,Masses.center,p.total_cast,real,mul_add]

lemma point_scale (a : ℚ) (A : Vec 3) :
    point (a • A) = (a:ℝ) • point A := by
  ext i
  simp [point]

/-- Each component is a sum of three rational coefficients times
the square roots of the three squared distances. -/
def component (p : Parameters) (Q : Triple 3) (A B C J : Vec 3) (i : Fin 3) :=
  ordering 0 (p.size Q * A i / (x Q)^2 + p.a*p.b*J i / x Q)
    (p.size Q * B i / (y Q)^2 + p.b*p.c*J i / y Q)
    (p.size Q * C i / (z Q)^2 + p.a*p.c*J i / z Q)
    0 (x Q) (y Q) (z Q) 0

def balanced (p : Parameters) (Q : Triple 3) (A B C J : Vec 3) :=
  decide (∀ i, p.component Q A B C J i = .eq)

lemma one_term (s v m a : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (s*v/(d^2)^2 + m*a/d^2)*√(d^2) = s*((d^3)⁻¹*v) + m/d*a := by
  rw [Real.sqrt_sq hd]
  rcases hd.eq_or_lt with h|h
  · simp [← h]
  field_simp

noncomputable def weighted (q : Bodies E) (A B C : E) :=
  (‖q.2.1-q.1‖^3)⁻¹ • A + (‖q.2.2-q.2.1‖^3)⁻¹ • B + (‖q.2.2-q.1‖^3)⁻¹ • C

lemma norm_nonneg_rat (A : Vec 3) : 0 ≤ dot A A :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end ThreeBody.Exact.Parameters
