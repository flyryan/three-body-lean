import DoubleBands
import DoubleSign

/-! Cyclic closure turns the three Hermite obstructions into a
definite quadratic form, with coefficients of known sign at launch. -/
namespace Three.DoubleGeometry
noncomputable section
open RealPhase Outward.Example ExitPlane ExitLine ExitCycle ExitWave ExitSpinPlane
open ImpulseSieve hiding area
variable {b : Point} {e f l : Edge}

def bracket (b : Point) (e f : Edge) :=
  (alt m b e + alt m b f)*dot b e f +
    (center b (offset m b 1) f - center b (offset m b 1) e)*area b e f

def weight (b : Point) (e f : Edge) := alt m b e*alt m b f*bracket b e f

lemma pair (s : Scalene b) (e f : Edge) :
    J b e ⋆₃ cyc (offset m b 1) f =
    center b (offset m b 1) f * area b e f + alt m b f * dot b e f := by
  rw [decomposition s m,dot_add,dot_mul,dot_mul,turned s]
  rfl

lemma self (s : Scalene b) (e : Edge) :
    J b e ⋆₃ cyc (offset m b 1) e = torque m b e * len (pole b) := by
  rw [pair s,area,dot_comm,ortho,mul_zero,zero_add,ExitSpinPlane.square,alt,
    div_mul_cancel₀ _ (s.positive e).ne']

theorem cyclic (s : Scalene b) (x : e≠l) (y : f≠l) (z : f≠e) :
    bracket b e f = (torque m b l-torque m b e-torque m b f)*len (pole b) := by
  have j : J b e+J b f = -J b l := by
    rw [J,J,J,← cross_sum,eq_neg_of_add_eq_zero_left (sum_cyc b x y z),
      ← neg_one_smul ℝ,cross_scaled,neg_one_smul]
  have o := eq_neg_of_add_eq_zero_left (sum_cyc (offset m b 1) x y z)
  have a : (J b e+J b f) ⋆₃ (cyc (offset m b 1) e + cyc (offset m b 1) f) =
      torque m b l*len (pole b) := by
    rw [j,o,← neg_one_smul ℝ (J b l),← neg_one_smul ℝ (cyc _ l),mul_dot,dot_mul,self s]
    ring
  rw [add_dot,dot_add,dot_add,self s,self s,pair s,pair s,anti b e f,
    show dot b f e = dot b e f from dot_comm _ _] at a
  unfold bracket
  linear_combination a

theorem signs (s : Scalene b) (h : DoubleBands.Bounds b) :
    0 < weight b .x .y ∧ 0 < weight b .x .z ∧ 0 < weight b .y .z := by
  have p : 0 < len (pole b) := lt_of_le_of_ne (Real.sqrt_nonneg _)
    ((length_pos_iff _).mpr s.open_area).symm
  have tx : torque m b .x < 0 := by linarith only [h.tx.2]
  have ty : torque m b .y < 0 := by linarith only [h.ty.2]
  have tz : 0 < torque m b .z := by linarith only [h.tz.1]
  have x : alt m b .x < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos tx p) (s.positive _)
  have y : alt m b .y < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ty p) (s.positive _)
  have z : 0 < alt m b .z := div_pos (mul_pos tz p) (s.positive _)
  refine ⟨?_,?_,?_⟩
  · rw [weight,cyclic (l:=.z) s (by decide) (by decide) (by decide)]
    exact mul_pos (mul_pos_of_neg_of_neg x y) (mul_pos (by linarith) p)
  · rw [weight,cyclic (l:=.y) s (by decide) (by decide) (by decide)]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos x z)
      (mul_neg_of_neg_of_pos (by linarith only [ty,h.tx.1,h.tz.1]) p)
  rw [weight,cyclic (l:=.x) s (by decide) (by decide) (by decide)]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos y z)
    (mul_neg_of_neg_of_pos (by linarith only [tx,h.ty.1,h.tz.1]) p)

theorem exclude {K : Type} [Field K] (i : ℝ →+* K) {z : Edge → ℝ} {n : Edge → K} {k : K}
    (s : Scalene b) (h : DoubleBands.Bounds b) (r : tri z=0) (v : z≠0) (t : tri n=0)
    (pairs : ∀ e f, e≠f → DoubleSign.mixed i z n e f = -k*i (weight b e f)) :
    k=0 ∧ n=0 := by
  obtain ⟨x,y,u⟩ := signs s h
  exact DoubleSign.exclude i r v t x y u (pairs _ _ (by decide))
    (pairs _ _ (by decide)) (pairs _ _ (by decide))

end
end Three.DoubleGeometry
