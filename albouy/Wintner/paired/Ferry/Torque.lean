module

public import Ferry.Reserve

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
def late_spin (c : ℝ) (Z A : V ℝ) :=
  (-3/2*lead c) • (Z ⨯₃ A)
def offset (Z A : V ℝ) :=
  (3/2:ℝ) • ((Z ⨯₃ A) ⨯₃ Z)

lemma balance_spin (z f w : ℝ→V ℝ) (t : ℝ) (a : 0<radius z t) (b : 0<t) :
    (rate z w t)⁻¹ • (z t ⨯₃ f t)=
    (step (radius z) t*(ratio z w t/2-1))⁻¹ •
      (direction z t ⨯₃ (t • (radius z t^2 • f t))) := by
  simp only [rate,step,half,direction,ray,map_smul,LinearMap.smul_apply,smul_smul,mul_inv]
  congr 1
  have u:= Real.sqrt_pos.mpr a
  field_simp

variable (p : Duo c z w g f) (s : Parabolic c z w)
    (e : Tendsto (direction z) atTop (𝓝 Z))
    (df : Tendsto (fun t=>t • (radius z t^2 • f t)) atTop (𝓝 (lead c^2 • A)))
include p s

lemma rate_down : ∀ᶠ t in atTop,rate z w t < 0 := by
  filter_upwards [p.pos,eventually_gt_atTop (0:ℝ),(ratio_limit p s).eventually
    (gt_mem_nhds (by norm_num:(2:ℝ)/3<2))] with t a b h
  exact mul_neg_of_pos_of_neg (show 0<half (radius z) t/t by unfold half;positivity)
    (by linarith)

include e df in
lemma leading :
    Tendsto (fun t=>(rate z w t)⁻¹ • (z t ⨯₃ f t)) atTop (𝓝 (late_spin c Z A)) := by
  have h:= (scale_step p s).mul (((ratio_limit p s).div_const 2).sub_const 1)
  have n : lead c * ((2:ℝ)/3/2-1)≠0 := mul_ne_zero (lead_pos p.mass).ne' (by norm_num)
  have m:=(h.inv₀ n).smul (limit_cross e df)
  change Tendsto _ _ (𝓝 ((lead c * ((2:ℝ)/3/2-1))⁻¹ • (Z ⨯₃ (lead c^2 • A)))) at m
  rw [map_smul,smul_smul,show (lead c * ((2:ℝ)/3/2-1))⁻¹*lead c^2=(-3/2*lead c) by
    have k:=lead_pos p.mass
    field_simp
    ring] at m
  refine m.congr' ?_
  filter_upwards [p.pos,eventually_gt_atTop (0:ℝ)] with t a b
  exact (balance_spin z f w t a b).symm

end Ferry
