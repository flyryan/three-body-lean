module

public import Ferry.Time
public import Ferry.End

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
def excess (z g : ℝ→V ℝ) (c t : ℝ) :=
  radius z t^2 • g t - (-c) • ray z (radius z) t

variable (p : Duo c z w g f) (b₀ : Parabolic c z w)
include p b₀

lemma vanish_tide : Tendsto (fun t=>zoom t • excess z g c t) atTop (𝓝 0) := by
  obtain ⟨K,k,d⟩:=p.tide
  have e := (b₀.rate.const_mul K).div_atTop Real.tendsto_log_atTop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ e
  filter_upwards [d,p.gravity,p.pos,eventually_gt_atTop (1:ℝ)] with t i h a u
  have l:=Real.log_pos u
  have t₀:0<t:=by linarith
  have x : excess z g c t= radius z t^2 • f t := by
    rw [excess,h,smul_add,smul_smul,ray,smul_smul,
      show radius z t^2*(-c / radius z t^3)= -c*(radius z t)⁻¹ by field_simp]
    abel
  rw [x,zoom,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos t₀ l),
    Real.norm_eq_abs,abs_of_pos (sq_pos_of_pos a)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i (sq_nonneg _))
    (div_pos t₀ l).le).trans
  exact le_of_eq (by field_simp)

lemma scale_step :
    Tendsto (step (radius z)) atTop (𝓝 (3/2*√(2*c))) :=
  p.height_limit b₀.radial_motion

end Ferry
