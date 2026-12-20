module

public import Ferry.Heading

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
lemma capped_smul (p : Tendsto y₀ atTop (𝓝 b)) (c : capped x) :
    capped (fun t=>y₀ t • x t) := by
  obtain ⟨K,k⟩:=c
  refine ⟨(‖b‖+1)*K,?_⟩
  filter_upwards [k,p.norm.eventually (ge_mem_nhds (lt_add_one ‖b‖))] with t j h
  rw [norm_smul]
  gcongr

lemma decay (e : ∀ᶠ t in atTop,HasDerivAt x ((t^2)⁻¹ • y t) t) (k : capped y) :
    ∃ X, Tendsto x atTop (𝓝 X) := by
  obtain ⟨K,d⟩:=k
  have g (i : Idx) : ∃ a,Tendsto (fun t=>x t i) atTop (𝓝 a) := by
    refine Horizon.converge (fall (-K)) ?_
    filter_upwards [d,e,eventually_gt_atTop (0:ℝ)] with t s h b
    have m : HasDerivAt (fun u=>-K/u) (K/t^2) t := by
      convert (hasDerivAt_const t (-K)).fun_div (hasDerivAt_id' _) b.ne' using 1
      ring
    refine ⟨_,_,hasDerivAt_pi.mp h i,m,?_⟩
    rw [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,abs_div,abs_of_pos (by positivity : 0<t^2)]
    exact div_le_div_of_nonneg_right ((norm_le_pi_norm (y t) i).trans s) (sq_nonneg _)
  choose X y using g
  exact ⟨X,tendsto_pi_nhds.mpr y⟩

lemma bearing (p : Duo c z w g f) (s : Parabolic c z w)
    (k : Tendsto (momentum z w) atTop (𝓝 0)) : ∃ Z, Tendsto (direction z) atTop (𝓝 Z) :=
  decay (heading p) (capped_smul ((scale_step p s).inv₀ (lead_pos p.mass).ne')
    (cap_cross (capped_swing p s k) p.north))

end Ferry
