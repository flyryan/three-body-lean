import RateVirialPull

/-! A separated linear exit forces nonnegative total energy by vanishing of the potential. -/
namespace Three.RateVirial
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap ScaleRay RateRigid
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point}


lemma limit (h : Apart b) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (e : Edge) (A : ℝ) : Tendsto (fun t=>A/RealPhase.dist (p t).pair e) atTop (𝓝 0) := by
  have c : Continuous (fun q : Point=>RealPhase.dist q e) :=
    Real.continuous_sqrt.comp (ExitVariation.length_cont e)
  have g:=((tendsto_const_nhds (x:=A)).mul
    (show Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero)).div
    (c.continuousAt.tendsto.comp l) (h e)
  rw [mul_zero,zero_div] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t z
  change A*t⁻¹/RealPhase.dist (t⁻¹ • (p t).pair) e=A/RealPhase.dist (p t).pair e
  rw [PathForce.dist_smul,abs_of_pos (inv_pos.mpr z)]
  rw [mul_comm (t⁻¹) (RealPhase.dist _ _),mul_div_mul_right _ _ (inv_ne_zero z.ne')]

lemma energy_nonneg (j : ∀ᶠ t in atTop,t∈I)
    (h : Apart b) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (f : ∀ t∈I,m.energy (p t) (w t)=E) : 0≤E := by
  have g : Tendsto (fun t=>m.potential (p t)) atTop (𝓝 0) := by
    simpa only [Triple.dist_x,Triple.dist_y,Triple.dist_z,zero_add,potential] using
      (((limit h l .x (m.G*m.m₁*m.m₂)).add (limit h l .y (m.G*m.m₂*m.m₃))).add
        (limit h l .z (m.G*m.m₁*m.m₃)))
  have q := (tendsto_const_nhds (x:=E)).add g
  rw [add_zero] at q
  apply ge_of_tendsto q
  filter_upwards [j] with t y
  rw [←f t y,energy,sub_add_cancel]
  exact mul_nonneg (by norm_num) (add_nonneg
    (add_nonneg (mul_nonneg m.h₁.le (RealPhase.sq_nonneg _))
      (mul_nonneg m.h₂.le (RealPhase.sq_nonneg _)))
    (mul_nonneg m.h₃.le (RealPhase.sq_nonneg _)))

end
end Three.RateVirial
