module

public import ThreeBody.ReturnParameter

/-! # A radial reference arc at negative energy

Here a is the semimajor axis and l is the square root of twice the
absolute energy. Both are positive. The gravitational parameter is a l².
The independent parameter is the eccentric anomaly u.
-/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody.Sundman

structure Arc where
  a : ℝ
  l : ℝ
  axis : 0 < a
  speed : 0 < l

namespace Arc

variable (C : Arc) {u v T : ℝ}

def k := C.a*C.l^2
def e := -(C.l^2)/2
def radius (u : ℝ) := C.a*(1-cos u)
def elapsed (u : ℝ) := C.a/C.l*(u-sin u)
def velocity (u : ℝ) := C.l*sin u/(1-cos u)
def time (T u : ℝ) := T - C.elapsed u

lemma k_pos : 0 < C.k := mul_pos C.axis (sq_pos_of_pos C.speed)
lemma neg : C.e < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos C.speed)) two_pos

lemma radius_cont : Continuous C.radius := by unfold radius; fun_prop
lemma elapsed_cont : Continuous C.elapsed := by unfold elapsed; fun_prop
lemma time_cont (T : ℝ) : Continuous (C.time T) := continuous_const.sub C.elapsed_cont
@[simp] lemma radius_zero : C.radius 0 = 0 := by simp [radius]
@[simp] lemma elapsed_zero : C.elapsed 0 = 0 := by simp [elapsed]
@[simp] lemma radius_pi : C.radius π = 2*C.a := by simp [radius]; ring
@[simp] lemma elapsed_pi : C.elapsed π = C.a/C.l*π := by simp [elapsed]

lemma gap_pos (hu : u ∈ Ioo 0 (2*π)) : 0 < 1-cos u := by
  rw [sub_pos]
  rcases le_or_gt u π with h|h
  · simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl h hu.1
  have h' : 2*π-u ≤ π := by linarith only [h]
  simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl h' (sub_pos.mpr hu.2)

lemma radius_pos (hu : u ∈ Ioo 0 (2*π)) : 0 < C.radius u :=
  mul_pos C.axis (gap_pos hu)

lemma elapsed_pos (hu : 0 < u) : 0 < C.elapsed u :=
  mul_pos (div_pos C.axis C.speed) (sub_pos.mpr (Real.sin_lt hu))

lemma elapsed_deriv (u : ℝ) :
    HasDerivAt C.elapsed (C.radius u/C.l) u := by
  convert! ((hasDerivAt_id' u).sub (Real.hasDerivAt_sin u)).const_mul (C.a/C.l) using 1
  unfold radius
  ring

lemma time_deriv (T u : ℝ) :
    HasDerivAt (C.time T) (-(C.radius u/C.l)) u := by
  exact (C.elapsed_deriv u).const_sub T

theorem elapsed_strict : StrictMonoOn C.elapsed (Icc 0 (2*π)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) C.elapsed_cont.continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(C.elapsed_deriv x).deriv]
  exact div_pos (C.radius_pos hx) C.speed

lemma forward (hu : u ∈ Ioo 0 (2*π)) (ht : C.elapsed u ≤ T) :
    C.time T u ∈ Ico 0 T := ⟨sub_nonneg.mpr ht,sub_lt_self _ (C.elapsed_pos hu.1)⟩

lemma velocity_cont (hu : u ∈ Ioo 0 (2*π)) : ContinuousAt C.velocity u :=
  (continuousAt_const.mul continuous_sin.continuousAt).div
    (continuousAt_const.sub continuous_cos.continuousAt) (gap_pos hu).ne'

lemma momentum (hu : u ∈ Ioo 0 (2*π)) :
    C.radius u * C.velocity u = C.a*C.l*sin u := by
  have := gap_pos hu
  unfold radius velocity
  field_simp

lemma radius_deriv (hu : u ∈ Ioo 0 (2*π)) :
    HasDerivAt C.radius (C.radius u/C.l * C.velocity u) u := by
  convert! ((Real.hasDerivAt_cos u).const_sub 1).const_mul C.a using 1
  have := gap_pos hu
  have := C.speed
  unfold radius velocity
  field_simp

lemma velocity_deriv (hu : u ∈ Ioo 0 (2*π)) :
    HasDerivAt C.velocity (-(C.radius u/C.l)*(C.k/C.radius u^2)) u := by
  have hg := gap_pos hu
  have ha := C.axis
  have hl := C.speed
  convert! (((Real.hasDerivAt_sin u).const_mul C.l).div
    ((Real.hasDerivAt_cos u).const_sub 1) hg.ne') using 1
  unfold radius k
  field_simp
  linarith only [Real.sin_sq_add_cos_sq u]

lemma energy (hu : u ∈ Ioo 0 (2*π)) :
    C.radius u * C.velocity u ^ 2 = 2*C.e*C.radius u + 2*C.k := by
  have hg := gap_pos hu
  have ha := C.axis
  have hl := C.speed
  unfold radius velocity e k
  field_simp
  linarith only [Real.sin_sq_add_cos_sq u]

lemma radius_mono : StrictMonoOn C.radius (Icc 0 π) := by
  intro u hu v hv huv
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left
    (cos_lt_cos_of_nonneg_of_le_pi hu.1 hv.2 huv) 1) C.axis

lemma small_time (hu : u ∈ Ioc 0 π) : C.elapsed u ≤ (u/C.l)*C.radius u := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope C.elapsed (fun x => C.radius x/C.l) hu.1
    C.elapsed_cont.continuousOn (fun t _ => C.elapsed_deriv t)
  rw [C.elapsed_zero,sub_zero,sub_zero] at he
  have hm := C.radius_mono (show x ∈ Icc 0 π from ⟨hx.1.le,hx.2.le.trans hu.2⟩)
    (Ioc_subset_Icc_self hu) hx.2
  have hb := div_le_div_of_nonneg_right hm.le C.speed.le
  rw [he] at hb
  exact ((div_le_iff₀ hu.1).mp hb).trans_eq (by ring)

end Arc
end ThreeBody.Sundman
