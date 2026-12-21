module

public import LineMoment.Positive

@[expose] public section
noncomputable section
namespace LineMoment

/-! The elimination certificate does not divide by the gap discrepancy. -/
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
theorem factor (u v : ℝ) :
    pivot u v = 4*(v-1)*u^3*v^4*(1+u)*(u+v)*margin u v := by
  unfold pivot P Q S T E F D C B A R L K margin
  ring

theorem gaps {u v : ℝ} (hu : 0<u) (hv : 0<v) (eq : pivot u v=0) : v=1 := by
  rw [factor] at eq
  by_contra h
  have w:= margin_pos u v hu hv
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num : (4:ℝ)≠0) (sub_ne_zero.mpr h))
    (pow_ne_zero _ hu.ne')) (pow_ne_zero _ hv.ne')) (by positivity))
    (by positivity)) w.ne') eq

end LineMoment
