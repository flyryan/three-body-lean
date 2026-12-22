import TailFlightClock

/-! The position and velocity as nonsingular primitive formulas in ordinary time. -/
namespace Three.TailFlight
noncomputable section
open RealPhase PathForce TailKernel TailChart Filter Topology Set
variable {m : Data} {a b : Point} {k T σ d ν : ℝ} {H : Track}

def tail (f : Track) (T : ℝ) := P f (clock T) - (T+4) • M f (clock T)

def pos (m : Data) (k : ℝ) (a b : Point) (H : Track) (T : ℝ) :=
  (T+4) • a + b + (k * (2*Real.log (clock T))) • A m a + (2*k) • tail (R m a H) T

def vel (m : Data) (k : ℝ) (a : Point) (H : Track) (T : ℝ) :=
  a - (k * clock T ^ 2) • A m a - (2*k) • M (R m a H) (clock T)

theorem tail_rate (f : Track) (h : -3 < T) :
    HasDerivAt (tail f) (-M f (clock T)) T := by
  have t := (P_time f h).sub (((hasDerivAt_id' T).add_const 4).smul (M_time f h))
  convert! t using 1
  simp only [one_smul]
  have e : (T+4) • ((-(clock T^3)/2) • (clock T^2 • view f (index h))) =
      (-(clock T^3)/2) • view f (index h) := by
    rw [smul_comm (-(clock T^3)/2) (clock T^2), smul_smul (T+4), clock_eq h, one_smul]
  rw [e]
  abel

theorem first (m : Data) (k : ℝ) (a b : Point) (H : Track) (h : -3 < T) :
    HasDerivAt (pos m k a b H) (vel m k a H T) T := by
  have t := (((((hasDerivAt_id' T).add_const 4).smul_const a).add_const b).add
    (((clock_log h).const_mul k).smul_const (A m a))).add
      ((tail_rate (R m a H) h).const_smul (2*k))
  convert! t using 1
  simp only [vel, one_smul, mul_neg, neg_smul, smul_neg, sub_eq_add_neg]

theorem second_raw (m : Data) (k : ℝ) (a : Point) (H : Track) (h : -3 < T) :
    HasDerivAt (vel m k a H)
    ((k*clock T^4) • (A m a + clock T • view (R m a H) (index h))) T := by
  have t := ((((clock_square h).const_mul k).smul_const (A m a)).const_sub a).sub
    ((M_time (R m a H) h).const_smul (2*k))
  convert! t using 1
  funext i
  simp only [Pi.smul_apply,Pi.neg_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem norm_pos (u : Sol m k a b H) (h : -3 < T) :
    view (state a H) (index h) = clock T ^ 2 • pos m k a b H T := by
  rw [TailChart.line,u.sample,smul_add,smul_add,
    smul_comm (index h:ℝ) k (view (L (R m a H)) (index h)),L_equation]
  simp only [index_def, pos, tail]
  have e := clock_eq h
  funext i
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  linear_combination (-(a i) + 2*k*M (R m a H) (clock T) i) * e

theorem apart (u : Sol m k a b H) (h : -3 < T) : Apart (pos m k a b H T) := by
  have e := u.safe (index h)
  rw [norm_pos u h] at e
  intro j
  have t := e j
  rw [dist_smul] at t
  exact right_ne_zero_of_mul t

theorem second (u : Sol m k a b H) (h : -3 < T) :
    HasDerivAt (vel m k a H) (k • A m (pos m k a b H T)) T := by
  have w := second_raw m k a H h
  rw [← index_def h] at w
  rw [←u.force, norm_pos u h, positive m (sq_pos_of_pos (clock_pos h)), index_def,
    smul_smul] at w
  rwa [show k * clock T^4 * ((clock T ^ 2)⁻¹)^2 = k by
    have z := (clock_pos h).ne'
    field_simp] at w

end
end Three.TailFlight
