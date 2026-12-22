import ExitLengthFinal

/-! For arbitrary positive gravity and any separated limiting vector pair, choose a short coupling and restore units. -/
namespace Three.ExitWitness
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitScalene RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {p u : ℝ→Triple} {w : Triple}


lemma chart (m : Data) (h : Apart v) :
    ∃ k d H, Scales m k d 1 ∧ Sol m k v 0 H := by
  obtain ⟨w,a⟩ := TailChart.solve m (free_zero h)
  have near : Tendsto (fun k : ℝ=>(k,v,(0:Point))) (𝓝[>] 0) (𝓝 (0,v,(0:Point))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
  have pos : ∀ᶠ k in 𝓝[>] (0:ℝ),0<k := self_mem_nhdsWithin
  obtain ⟨k,r,q⟩ := (pos.and (near.eventually a.solutions)).exists
  refine ⟨k,m.G/k,w (k,v,0),⟨div_pos m.hG r,one_pos,?_⟩,q⟩
  rw [one_pow,mul_one,mul_div_cancel₀ _ r.ne']

lemma limit (l : Sol m g v b H) (r : Scales m g d 1) :
    ExitSpeed.flight v (run m g v b H 1 d 1) := by
  have w := (TailFlight.ratio l).comp
    (tendsto_id.const_mul_atTop (div_pos one_pos r.distance))
  have h : Tendsto (fun t:ℝ=>1+4*d*t⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_inv_atTop_zero.const_mul (4*d)).const_add 1
  have a := h.smul w
  rw [one_smul] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,id_eq,run,TailFlight.factor,mul_one,smul_smul]
  congr 1
  have hd := r.distance
  have u : 0 < 1/d*t+4 := by positivity
  field_simp

end
end Three.ExitWitness
