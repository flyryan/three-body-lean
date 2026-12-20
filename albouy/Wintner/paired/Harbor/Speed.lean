module

public import Harbor.Surplus

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
lemma radial_bound (z w : ℝ→V ℝ) (h : 0<radius z t) :
    |radial z w t| ≤ 3*len (w t) := by
  rw [radial,abs_div,abs_of_pos h,div_le_iff₀ h]
  apply (dot_bound _ _).trans
  have a:= mul_le_mul_of_nonneg_left (le_len (w t)) (mul_nonneg (by norm_num : (0:ℝ)≤3) h.le)
  rw [mul_right_comm 3 (len (w t))]
  exact a

variable (p : Duo c z w g f)
include p

lemma Duo.height_rate :
    ∀ᶠ t in atTop,HasDerivAt (fun s=>radius z s*√(radius z s))
      (3/2*(√(radius z t)*radial z w t)) t := by
  filter_upwards [p.rad,p.pos] with t h e
  convert h.mul (h.sqrt e.ne') using 1
  have k:=Real.sqrt_pos.mpr e
  field_simp
  rw [Real.sq_sqrt e.le]
  ring

lemma Duo.north : capped (ray z (radius z)) := by
  refine ⟨1,p.pos.mono fun t h=>?_⟩
  rw [ray,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_one]
  exact le_len _

lemma Duo.damping : ∀ᶠ t in atTop, √(radius z t)*len (w t) ≤ 2*c+2 := by
  have e:=p.mass
  filter_upwards [p.speed,p.pos] with t h r
  have g : (√(radius z t)*len (w t))^2 ≤ 2*c+1 := by
    rw [mul_pow,Real.sq_sqrt r.le]
    exact h
  nlinarith [sq_nonneg (√(radius z t)*len (w t)-1)]

lemma Duo.runner : capped (drift w (radius z)) := by
  refine ⟨2*c+2,?_⟩
  filter_upwards [p.pos,p.damping] with t h j
  exact (le_len _).trans (by rw [drift,Horizon.norm_scale _ (Real.sqrt_pos.mpr h)]; exact j)

end Harbor
