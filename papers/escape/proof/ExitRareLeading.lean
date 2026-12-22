import ExitRareSamples

/-! An unbounded zero sequence annihilates every leading polynomial. -/
namespace Three.ExitRare
noncomputable section
open Filter Topology Asymptotics LogShear Real
variable {p : FormalMultilinearSeries ℝ (ℝ×ℝ) ℝ} {f : ℝ×ℝ → ℝ}
  {w : ℝ→ℝ} {F : ℝ→ℝ→ℝ} {P Q : ℝ→ℝ} {s : ℝ}

lemma vanish (h : HasFPowerSeriesAt f p 0) (r : Tendsto w atTop atTop)
    (e : ∀ t,f (sample (w t) 0)=0)
    (n : ℕ) (b : ∀ i<n, ∀ s, p i (fun _ => slope s)=0) :
    ∀ s, p n (fun _ => slope s)=0 := by
  obtain ⟨q,k⟩ := diagonal p n
  obtain ⟨C,_,u⟩ := (h.isBigO_sub_partialSum_pow (n+1)).exists_pos
  have g : Tendsto (fun t => q.eval (w t)) atTop (𝓝 0) := by
    have t₁ : Tendsto (fun t => C*(‖sample t 0‖^(n+1)/(exp (-t))^n)) atTop (𝓝 0) := by
      simpa using (divide n).const_mul C
    have t₂ := t₁.comp r
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t₂
      (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    filter_upwards [r.eventually ((LogShear.near 0).eventually u.bound)] with T a
    let t := w T
    have z : f (sample t 0)=0:=e T
    change ‖q.eval t‖≤C*(‖sample t 0‖^(n+1)/(exp (-t))^n)
    have y : p.partialSum (n+1) (sample t 0)=p n (fun _ => sample t 0) := by
      refine Finset.sum_eq_single _ (fun i h' d => ?_) (fun d => ?_)
      · have j := (Finset.mem_range_succ_iff.mp h').lt_of_ne d
        rw [scale_term,b i j,mul_zero]
      exact (d (Finset.mem_range.mpr (by omega))).elim
    rw [zero_add,z,y,zero_sub,norm_neg,scale_term,add_zero,k,norm_mul,norm_pow,
      norm_pow,norm_norm,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _)] at a
    rw [←mul_div_assoc,le_div_iff₀ (pow_pos (exp_pos _) _),mul_comm]
    exact a
  have r := poly q r g
  intro s
  rw [k,r,Polynomial.eval_zero]


end
end Three.ExitRare
