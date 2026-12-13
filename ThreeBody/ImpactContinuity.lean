module

public import ThreeBody.ImpactPositions

/-! # Continuity of the terminal positions with respect to initial positions and velocities -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {Z : State E}

lemma close_tail (M : Masses) (c : ℝ) (ht : 0 < T) {ε : ℝ} (he : 0 < ε) :
    ∃ t ∈ Ioo 0 T, (T-t)*c < leastMass M*ε^2 := by
  have hi : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun u => (T-u)*c) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self,zero_mul,id_eq] using! (hi.const_sub T).mul_const c
  have hp := mul_pos (least_pos M) (sq_pos_of_pos he)
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht)).and (hc.eventually (gt_mem_nhds hp))).exists

theorem HitsLine.impact_continuous [CompleteSpace E] (H : HitsLine M Z)
    (hn : NoSpin M Z.1 Z.2) :
    ContinuousWithinAt (impact M) (stillSet M) Z := by
  obtain ⟨q,v,he,G,hi⟩ := H.impact_spec
  obtain ⟨F,hf⟩ := M.exists_euler
  have hq : triangle Z.1 := by rw [← he];exact G.rank 0 G.start
  let S := untilLine M Z + 1
  have hs : untilLine M Z < S := lt_add_one _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₃ : 0 < ε/3 := by positivity
  obtain ⟨u,hu,hb⟩ := close_tail M (moveCap M F Z.1 Z.2 S) G.time h₃
  have hc : Tendsto (untilLine M) (𝓝[stillSet M] Z) (𝓝 (untilLine M Z)) := H.time_continuous hn
  have h₂ := (hc.sub_const u).mul ((allowance_at M F hq S).tendsto.mono_left nhdsWithin_le_nhds)
  have hw : ∀ᶠ y in 𝓝 (phase q v u), dist y.1 (q u) < ε/3 :=
    Metric.tendsto_nhds.mp (continuous_fst.tendsto _) _ h₃
  have hu' := to_piece G.toStretch hu.2
  have hx := tracking hu.1.le hu' _ hw
  rw [he] at hx
  have h₁ : dist (impact M Z) (q u) < ε/3 := by
    have h := (H.distance hn hf hu' he hu.1 hs.le).trans_lt hb
    exact lt_of_pow_lt_pow_left₀ 2 h₃.le (lt_of_mul_lt_mul_left h (least_pos M).le)
  filter_upwards [H.near hn,hx.filter_mono nhdsWithin_le_nhds,hc.eventually (gt_mem_nhds hs),
    h₂.eventually (gt_mem_nhds hb),self_mem_nhdsWithin] with Y K hY hs' hb' hy
  obtain ⟨z,hz,hG,hg⟩ := hY
  have h₄ : dist (impact M Y) (z u).1 < ε/3 := by
    have h := (K.distance hy hf hG hz hu.1 (le_of_lt hs')).trans_lt hb'
    exact lt_of_pow_lt_pow_left₀ 2 h₃.le (lt_of_mul_lt_mul_left h (least_pos M).le)
  rw [dist_comm] at h₁
  apply lt_of_le_of_lt (dist_triangle4 _ (z u).1 (q u) _)
  linarith only [h₄,hg,h₁]

end ThreeBody.Release
