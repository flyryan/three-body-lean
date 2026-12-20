module

public import Ferry.Torque
public import Horizon.Drift

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable (p : Duo c z w g f) (s : Parabolic c z w)
    (e : Tendsto (direction z) atTop (𝓝 Z))
    (df : Tendsto (fun t=>t • (radius z t^2 • f t)) atTop (𝓝 (lead c^2 • A)))
    (j₀ : Tendsto (momentum z w) atTop (𝓝 0))
include p s e df j₀

lemma spin_limit :
    Tendsto (unit_turn z w) atTop (𝓝 (late_spin c Z A)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have b : ∀ᶠ t in atTop,HasDerivAt (fun t=>momentum z w t i) ((z t ⨯₃ f t) i) t :=
    (derivative_spin p).mono fun _ r=>hasDerivAt_pi.mp r i
  have l : ∀ᶠ t in atTop,0<half (radius z) t := by
    filter_upwards [p.pos,eventually_gt_atTop (0:ℝ)] with t h a
    unfold half;positivity
  have k : Tendsto (fun t=>(z t ⨯₃ f t) i/rate z w t) atTop (𝓝 (late_spin c Z A i)) := by
    refine (tendsto_pi_nhds.mp (leading p s e df) i).congr' (Eventually.of_forall fun t=>?_)
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  refine (end_ratio b (derivative_half p) (tendsto_pi_nhds.mp j₀ i)
    (half_zero p s) l (rate_down p s) k).congr' ?_
  filter_upwards [p.pos,eventually_gt_atTop (0:ℝ),l] with t a h r
  rw [related w a h,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ r.ne']

lemma turn_limit :
    Tendsto (twist z w) atTop (𝓝 (-offset Z A)) := by
  have n : lead c≠0 := (lead_pos p.mass).ne'
  have h:=( (scale_step p s).inv₀ n).smul (limit_cross (spin_limit p s e df j₀) e)
  change Tendsto (twist z w) _ (𝓝 ((lead c)⁻¹ • (late_spin c Z A ⨯₃ Z))) at h
  unfold late_spin at h
  rw [map_smul,LinearMap.smul_apply,smul_smul,show (lead c)⁻¹*(-3/2*lead c)=-(3/2) by
    field_simp,neg_smul] at h
  exact h

lemma position_limit :
    Tendsto (fun t=>t • (direction z t-Z)) atTop (𝓝 (offset Z A)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have b : ∀ᶠ t in atTop,HasDerivAt (fun t=>direction z t i) (twist z w t i/t/t) t := by
    filter_upwards [heading p] with t h
    convert hasDerivAt_pi.mp h i using 1
    rw [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,div_eq_mul_inv,←inv_pow]
    ring
  obtain ⟨d,k,q⟩:=Horizon.first_tail b (tendsto_pi_nhds.mp (turn_limit p s e df j₀) i)
  rw [tendsto_nhds_unique k (tendsto_pi_nhds.mp e i),Pi.neg_apply,neg_neg] at q
  exact q

end Ferry
