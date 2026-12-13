module

public import ThreeBody.ReleaseEnd

/-! # The actual first-contact positions depend continuously on the release positions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

lemma short_tail (M : Masses) (h : ℝ) (ht : 0 < T) {ε : ℝ} (he : 0 < ε) :
    ∃ u ∈ Ioo 0 T, 2*(T-u)*(h*T) < leastMass M*ε^2 := by
  have hi : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun u => 2*(T-u)*(h*T)) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self,mul_zero,zero_mul,id_eq] using! ((hi.const_sub T).const_mul 2).mul_const (h*T)
  have hp := mul_pos (least_pos M) (sq_pos_of_pos he)
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht)).and (hc.eventually (gt_mem_nhds hp))).exists

variable [CompleteSpace E]

theorem FirstContact.landing_limit (H : FirstContact M T q v) :
    Tendsto (landing M) (𝓝 (q 0)) (𝓝 (q T)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₃ : 0 < ε/3 := by positivity
  obtain ⟨u,hu,hb⟩ := short_tail M (M.binding (q 0)) H.time h₃
  have h₁ := H.end_lt (Ioo_subset_Ico_self hu) h₃ hb
  have hc := H.clock_continuous
  have h₂ := ((hc.sub_const u).const_mul 2).mul
    ((binding_at M (H.rank _ (left_mem_Ico.mpr H.time))).tendsto.mul hc)
  have hn : ∀ᶠ y in 𝓝 (phase q v u), dist y.1 (q u) < ε/3 :=
    Metric.tendsto_nhds.mp (continuous_fst.tendsto _) _ h₃
  filter_upwards [(H.truncate hu).track hn,hc.eventually (lt_mem_nhds hu.2),
    h₂.eventually (gt_mem_nhds hb)] with X hX ht' hb'
  obtain ⟨p,w,hp,G,hg⟩ := hX
  obtain ⟨y,z,hy,K,he⟩ := landing_spec M (Q := X)
    (by rw [← hp];exact G.rank 0 (left_mem_Icc.mpr hu.1.le))
  have ha := (K.truncate ⟨hu.1,ht'⟩).agree G (hy.trans hp.symm)
    (right_mem_Icc.mpr hu.1.le) le_rfl
  have ha' : y u = p u := congrArg Prod.fst ha
  have h₄ := K.end_lt ⟨hu.1.le,ht'⟩ h₃ (by rw [hy];exact hb')
  change dist (p u) (q u) < ε/3 at hg
  rw [he,ha'] at h₄
  rw [dist_comm] at h₁
  apply lt_of_le_of_lt (dist_triangle4 _ (p u) (q u) _)
  linarith only [h₄,hg,h₁]

theorem landing_continuous (M : Masses) (h : triangle Q) : ContinuousAt (landing M) Q := by
  obtain ⟨q,v,he,H⟩ := first_contact M h
  rw [ContinuousAt,← he,H.end_eq]
  exact H.landing_limit

end ThreeBody.Release
