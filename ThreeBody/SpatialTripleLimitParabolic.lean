module

public import ThreeBody.SpatialTripleLimitFloors

/-! # Choosing the date by rational arithmetic at zero energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release hiding gap
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

lemma zero_range : Range (9*√2) := ⟨by positivity,le_rfl⟩

lemma parabolic_speed (ht : t<date (9*√2)) :
    √(radius (9*√2) t)*closing (9*√2) t=1 := by
  have hr := zero_range.size_pos ht
  have hv := zero_range.down ht
  apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
  rw [mul_pow,sq_sqrt hr.le]
  have hi := zero_range.balance ht
  rw [mul_div_cancel_right₀ _ (by positivity),sub_self] at hi
  linarith only [hi]

lemma parabolic_time (ht : t<date (9*√2)) :
    t+2/3*radius (9*√2) t*√(radius (9*√2) t)=2/3 := by
  let G : ℝ := 9*√2
  let a (s : ℝ) := s+2/3*radius G s*√(radius G s)
  have hd (s : ℝ) (hs : s∈Iio (date G)) : HasDerivAt a 0 s := by
    have hh : Range G := zero_range
    have hr := hh.size_pos hs
    have hm : √(radius G s)*closing G s=1 := parabolic_speed hs
    have ha := hh.falling hs
    convert! (hasDerivAt_id' s).add ((ha.const_mul (2/3)).mul (ha.sqrt hr.ne')) using 1
    field_simp
    have he := sq_sqrt hr.le
    linear_combination 3*√(radius G s)*hm - closing G s*he
  have he := isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) (mem_Iio.mpr ht) (mem_Iio.mpr zero_range.time)
  simpa only [a,G,zero_range.start_radius,sqrt_one,zero_add,mul_one] using he

def observe (x : ℝ) := 2/3*(1-x^3)

theorem rational_date (ht : t<date (9*√2)) (hr : radius (9*√2) t=x^2)
    (hx : 0<x) : t=observe x := by
  have he := parabolic_time ht
  rw [hr,sqrt_sq hx.le] at he
  unfold observe
  linarith only [he]

end TripleLimit
end ThreeBody.Space
