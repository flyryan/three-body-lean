module

public import ThreeBody.RadialSeriesExtremes

/-! # A computable earliest time using just initial inertia, energy and inward rate -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

def initialTime (e x d : ℝ) := value (x/d) (2*e*x/d^2)
def initialLower (n : ℕ) (e x d : ℝ) := partialTime n (x/d) (2*e*x/d^2)
def initialUpper (n : ℕ) (e x d : ℝ) := cap n (x/d) (2*e*x/d^2)

lemma fitted_time (he : 0 ≤ e) (hi : 0 < x) (hr : r < 0)
    (hk : 0 < effective e x r) :
    radialTime e (effective e x r) x = initialTime e x (-r) := by
  have hx := sqrt_pos.mpr hi
  have hw := weight_effective he hk hi hr.le rfl
  rw [radialTime,scale_eq he hk hx,fraction_eq he hk hx,hw,sq_sqrt hi.le]
  rfl

lemma coeff_range (he : 0 ≤ e) (hi : 0 < x) (hd : 0 < d) (hb : 2*e*x < d^2) :
    2*e*x/d^2 ∈ Ico (0:ℝ) 1 :=
  ⟨by positivity,(div_lt_one (by positivity)).mpr hb⟩

theorem initial_interval (he : 0 ≤ e) (hi : 0 < x) (hd : 0 < d) (hb : 2*e*x < d^2)
    (n : ℕ) : initialTime e x d ∈ Icc (initialLower n e x d) (initialUpper n e x d) :=
  enclosure (by positivity : 0 ≤ x/d)
    (Ico_subset_Icc_self (coeff_range he hi hd hb)) n

theorem initial_width (n : ℕ) :
    initialUpper n e x d - initialLower n e x d = (x/d)*(2*e*x/d^2)^n / (2*n+1) :=
  width_exact _ _ _

theorem parabolic (hi : 0 < x) (hd : 0 < d) :
    initialTime 0 x d = 2*x/(3*d) := by
  simp only [initialTime,mul_zero,zero_mul,zero_div,value_zero (by positivity : 0 ≤ x/d)]
  ring

theorem positive (he : 0 < e) (hi : 0 < x) (hd : 0 < d) (hb : 2*e*x < d^2) :
    initialTime e x d ∈ Ioo (2*x/(3*d)) (x/d) := by
  rw [show 2*x/(3*d)=2*(x/d)/3 by ring]
  exact value_strict (by positivity) ⟨by positivity,(coeff_range he.le hi hd hb).2⟩

theorem initial_lower_bound (he : 0 ≤ e) (hi : 0 < x) (hd : 0 < d) (hb : 2*e*x < d^2) :
    2*x/(3*d) ≤ initialTime e x d := by
  rcases he.eq_or_lt with rfl|hp
  · exact (parabolic hi hd).ge
  exact (positive hp hi hd hb).1.le

end ThreeBody.Sundman.RadialSeries
