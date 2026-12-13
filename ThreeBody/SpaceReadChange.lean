module

public import ThreeBody.SpaceReadSeed
public import ThreeBody.SpaceStability

/-! # Verified first-order remainder on a twelve-width interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

lemma width_rate (M : Masses) (e : ℝ) :
    486 * fieldWeight M e * (12 * width M e) = 729/2560 := by
  have := fieldWeight_pos M e
  rw [width]
  field_simp
  norm_num

lemma twelve_displacement (H : Run M e z) (ht : |t| ≤ 12 * width M e) :
    ‖globe M e z t - globe M e z 0‖ < 3/100 := by
  have hp := fieldWeight_pos M e
  have hl : ‖globe M e z t - globe M e z 0‖ ≤ 51 * fieldWeight M e * ‖t-0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a _ => (H.globe_deriv a).hasDerivWithinAt)
      (fun a _ => Meter.field_bound _ _ (globe_bound _ _ _ _))
      convex_univ (mem_univ 0) (mem_univ t)
  rw [sub_zero,Real.norm_eq_abs] at hl
  refine (hl.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_lt ?_
  linarith only [width_rate M e]

lemma variation_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : ℝ → Y} {F : Y → Y} {K r : ℝ} (hK : 0 ≤ K) (hk : K*r = 729/2560)
    (hv : ∀ s, HasDerivAt v (F (v s)) s)
    (hL : ∀ a, ‖F (v a) - F (v 0)‖ ≤ K * ‖v a - v 0‖) (ht : |t| ≤ r) :
    ‖F (v t) - F (v 0)‖ ≤ 2/5 * ‖F (v 0)‖ := by
  let η := ‖F (v 0)‖
  have hm : 0 ≤ η := norm_nonneg _
  have he (a : ℝ) : ‖F (v a)‖ ≤ K * ‖v a - v 0‖ + η :=
    (norm_le_norm_sub_add (F (v a)) (F (v 0))).trans (add_le_add (hL a) le_rfl)
  have hb := short_growth (f := fun s => v s - v 0) (g := fun s => F (v s)) hK hm
    (show K*r < 1 by rw [hk]; norm_num)
    (fun a _ => (hv a).sub_const (v 0)) (fun a _ => he a) ht
  refine (hL t).trans ((mul_le_mul_of_nonneg_left hb hK).trans ?_)
  rw [sub_self,norm_zero,zero_add,←mul_div_assoc,mul_left_comm K η r,hk]
  change η * (729/2560) / (1 - 729/2560) ≤ 2/5 * η
  rw [mul_div_assoc,mul_comm (2/5:ℝ)]
  exact mul_le_mul_of_nonneg_left (by norm_num) hm

lemma field_motion (H : Run M e z) (ht : |t| ≤ 12 * width M e) :
    ‖sphereField M e (globe M e z t) - sphereField M e (globe M e z 0)‖ ≤
      2/5 * ‖sphereField M e (globe M e z 0)‖ :=
  variation_bound (v := globe M e z) (F := sphereField M e) (K := 486 * fieldWeight M e)
    (mul_nonneg (by norm_num) (fieldWeight_pos M e).le) (width_rate M e)
    H.globe_deriv (fun a => sphereField_lip (globe_bound M e z a) (globe_bound M e z 0)) ht

theorem drift_error (H : Run M e z) (ht : |t| ≤ 12 * width M e) :
    ‖globe M e z t - t • sphereField M e (globe M e z 0) - globe M e z 0‖ ≤
      2/5 * ‖sphereField M e (globe M e z 0)‖ * |t| := by
  let r := 12 * width M e
  let f := sphereField M e (globe M e z 0)
  have hr := (abs_nonneg t).trans ht
  have hm : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr,hr⟩
  have ha (s : ℝ) : HasDerivAt (fun x => globe M e z x - x • f)
      (sphereField M e (globe M e z s) - f) s := by
    simpa only [id_eq,one_smul] using! (H.globe_deriv s).sub ((hasDerivAt_id s).smul_const f)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (ha a).hasDerivWithinAt)
    (fun a h => field_motion H (abs_le.mpr h))
    (convex_Icc _ _) hm (abs_le.mp ht)
  simpa only [zero_smul,sub_zero,Real.norm_eq_abs] using he

end Reading

end ThreeBody.Space
