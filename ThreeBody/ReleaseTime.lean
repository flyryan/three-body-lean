module

public import ThreeBody.ReleaseWarning

/-! # Continuity of the first contact time, even at binary and triple collisions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable [CompleteSpace E]

theorem Drop.short {δ : ℝ} (H : Drop M t q v) (hd : 0 < δ)
    (ha : Urgent M δ (phase q v t)) : horizon M (q 0) < t+δ := by
  obtain ⟨p,w,he,G⟩ := first_contact M (H.rank 0 (left_mem_Icc.mpr H.time.le))
  rcases le_or_gt (horizon M (q 0)) t with h|h
  · exact h.trans_lt (lt_add_of_pos_right _ hd)
  have ht : t ∈ Ioo 0 (horizon M (q 0)) := ⟨H.time,h⟩
  have hw := (G.truncate ht).agree H he (right_mem_Icc.mpr H.time.le) le_rfl
  exact short_end G.segment (Ioo_subset_Ico_self ht) hd (by rwa [hw])

theorem FirstContact.clock_continuous (H : FirstContact M T q v) :
    Tendsto (horizon M) (𝓝 (q 0)) (𝓝 T) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨u,hu,hu'⟩ := exists_between (max_lt H.time hb)
    have hw := (H.truncate ⟨(le_max_left _ _).trans_lt hu,hu'⟩).track
      (R := fun _ => True) (Eventually.of_forall fun _ => trivial)
    filter_upwards [hw] with X hX
    obtain ⟨p,w,rfl,G,_⟩ := hX
    exact ((le_max_right _ _).trans_lt hu).trans_le G.le_horizon
  intro b hb
  obtain ⟨u,hu,hw⟩ := warning H.segment H.time H.continuous H.line ((b-T)⁻¹)
  have ha : Urgent M (b-T) (phase q v u) := hw
  have he := (H.truncate hu).track (urgency_near (H.rank _ (Ioo_subset_Ico_self hu)) ha)
  filter_upwards [he] with X hX
  obtain ⟨p,w,rfl,G,hg⟩ := hX
  exact (G.short (sub_pos.mpr hb) hg).trans (by linarith only [hu.2])

theorem horizon_continuous (M : Masses) (h : triangle Q) : ContinuousAt (horizon M) Q := by
  obtain ⟨q,v,he,H⟩ := first_contact M h
  exact (show Tendsto _ _ _ by simpa only [he] using H.clock_continuous)

end ThreeBody.Release
