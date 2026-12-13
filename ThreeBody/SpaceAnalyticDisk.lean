module

public import ThreeBody.SpaceAnalyticPicard

/-! # Uniform convergence of picard derivatives and a certified disk solution -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : F → F} {A r : ℝ}
  {a : ℂ} {x : F} {f : ℕ → ℂ → F}

lemma PicardChain.geometric (H : PicardChain G a r x f) (h : DiscBound G A r)
    (hx : ‖x‖ ≤ 1) {z : ℂ} (hz : z ∈ ball a r) (m : ℕ) :
    dist (f m z) (f (m+1) z) ≤ 1 * (1/2 : ℝ)^m := by
  rw [dist_comm, dist_eq_norm, one_mul]
  exact H.increment h hx m z hz

lemma PicardChain.limit [CompleteSpace F] (H : PicardChain G a r x f)
    (h : DiscBound G A r) (hx : ‖x‖ ≤ 1) :
    ∃ g : ℂ → F, g a = x ∧ (∀ z ∈ ball a r, ‖g z‖ ≤ 2) ∧
      (∀ m, ∀ z ∈ ball a r, ‖f m z - g z‖ ≤ 2 * (1/2:ℝ)^m) ∧
      ∀ z ∈ ball a r, HasDerivAt g (G (g z)) z := by
  let g : ℂ → F := fun z => limUnder atTop (fun m => f m z)
  have hg (z : ℂ) (hz : z ∈ ball a r) : Tendsto (fun m => f m z) atTop (𝓝 (g z)) :=
    tendsto_nhds_limUnder <| cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1/2) 1 (by norm_num) (H.geometric h hx hz))
  have hb (z : ℂ) (hz : z ∈ ball a r) : ‖g z‖ ≤ 2 :=
    le_of_tendsto' (hg z hz).norm (fun m => H.bound h hx m z hz)
  have he (m : ℕ) (z : ℂ) (hz : z ∈ ball a r) : ‖f m z - g z‖ ≤ 2 * (1/2:ℝ)^m := by
    rw [← dist_eq_norm]
    refine (dist_le_of_le_geometric_of_tendsto (1/2) 1 (by norm_num)
      (H.geometric h hx hz) (hg z hz) m).trans ?_
    exact le_of_eq (by ring)
  have hu : TendstoUniformlyOn (fun m z => G (f m z)) (fun z => G (g z)) atTop (ball a r) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hv : Tendsto (fun m : ℕ => A * (2 * (1/2:ℝ)^m)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul 2).const_mul A
    filter_upwards [hv.eventually (gt_mem_nhds hε)] with m hm z hz
    rw [dist_comm, dist_eq_norm]
    exact ((h.lip _ _ (H.bound h hx m z hz) (hb z hz)).trans
      (mul_le_mul_of_nonneg_left (he m z hz) (zero_le_one.trans h.large))).trans_lt hm
  refine ⟨g, ?_, hb, he, ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hg _ (mem_ball_self h.pos))
      tendsto_const_nhds (Eventually.of_forall H.center)
  intro z hz
  exact hasDerivAt_of_tendstoUniformlyOn (f := fun m => f (m+1)) isOpen_ball hu
    (Eventually.of_forall H.step) (fun w hw => (hg w hw).comp (tendsto_add_atTop_nat 1)) hz

theorem DiscBound.disk [CompleteSpace F] (h : DiscBound G A r) (a : ℂ) (hx : ‖x‖ ≤ 1) :
    ∃ g : ℂ → F, g a = x ∧ (∀ z ∈ ball a r, ‖g z‖ ≤ 2) ∧
      ∀ z ∈ ball a r, HasDerivAt g (G (g z)) z := by
  obtain ⟨f, H⟩ := h.chain a x
  obtain ⟨g,hg,hb,_,hd⟩ := H.limit h hx
  exact ⟨g,hg,hb,hd⟩

end ThreeBody.Space
