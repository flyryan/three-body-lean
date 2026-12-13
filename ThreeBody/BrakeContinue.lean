module

public import ThreeBody.BrakeLimit

/-! # At an ordinary endpoint velocities have limits and a positive area allows extension -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

theorem Contact.velocity_limit [CompleteSpace E] (H : Contact M T q v)
    (ho : Sundman.ordinary (q T)) : ∃ W, Tendsto v (𝓝[<] T) (𝓝 W) := by
  let K := ‖M.accel (q T)‖+1
  have hk : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hh : ∀ᶠ u in 𝓝[<] T, ‖M.accel (q u)‖ < K :=
    ((accel_regular M ho).continuousAt.tendsto.comp (end_tendsto H.time H.continuous)).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt H.time (show r < T from hr))
  have h₀ := (le_max_left _ _).trans_lt hs
  have h₁ := (le_max_right _ _).trans_lt hs
  apply register_end hs' (mul_pos H.time (sq_pos_of_pos hk))
  intro a b ha hb hab
  have hc : Icc a b ⊆ Ico 0 T := fun _ hu => ⟨h₀.le.trans (ha.trans hu.1),hu.2.trans_lt hb⟩
  have hv : ‖v b-v a‖ ≤ K * (b-a) := by
    exact norm_image_sub_le_of_norm_deriv_right_le_segment
      (fun _ hu => (H.newton _ (hc hu)).continuousAt.continuousWithinAt)
      (fun _ hu => (H.newton _ (hc (Ico_subset_Icc_self hu))).hasDerivWithinAt)
      (fun u hu => (show ‖M.accel (q u)‖ < K from
        h ⟨h₁.trans_le (ha.trans hu.1),hu.2.trans hb⟩).le) b (right_mem_Icc.mpr hab.le)
  apply (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
  have hu : b-a ≤ T := by linarith only [h₀,ha,hb]
  have hp := mul_le_mul_of_nonneg_left hu (mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg K))
  linarith only [hp]

lemma Contact.truncate (H : Contact M T q v) (ht : t ∈ Ioo 0 T) : Drop M t q v :=
  ⟨ht.1,H.rest,fun u hu => H.rank u ⟨hu.1,hu.2.trans_lt ht.2⟩,
    fun u hu => H.speed u ⟨hu.1,hu.2.trans_lt ht.2⟩,
    fun u hu => H.newton u ⟨hu.1,hu.2.trans_lt ht.2⟩⟩

theorem Drop.attach (H : Drop M t q v) {d : ℝ} (hd : 0 < d) {z : ℝ → State E}
    (hz : z 0 = (q t,v t))
    (hw : ∀ u ∈ Icc 0 d, triangle (z u).1 ∧ HasDerivAt z (field M (z u)) u) :
    t+d ≤ horizon M (q 0) := by
  let y := splice (phase q v) z t
  have he : Extension (field M) area t (phase q v) (t+d) y := by
    refine ⟨le_add_of_nonneg_right hd.le,fun _ h => before _ _ h.2,?_,
      fun _ hu => splice_derivative hu hz H.own.motion (fun s hs => (hw s hs).2)⟩
    intro u hu
    rcases le_total u t with h|h
    · rw [show y u = phase q v u from before _ _ h]
      exact H.rank u ⟨hu.1,h⟩
    rw [show y u = z (u-t) from after hz h]
    exact (hw _ ⟨sub_nonneg.mpr h,by linarith only [hu.2]⟩).1
  have hh := (H.extend he).le_horizon
  rw [show y 0 = phase q v 0 from before _ _ H.time.le] at hh
  exact hh

theorem Contact.more [CompleteSpace E] (H : Contact M T q v) (hq : triangle (q T)) :
    T < horizon M (q 0) := by
  obtain ⟨V,hV⟩ := H.velocity_limit (Sundman.ordinary_triangle M hq)
  have hp : ∀ᶠ z : State E in 𝓝 (q T,V), triangle z.1 :=
    (continuous_fst.tendsto (q T,V)).eventually (nearby_triangle hq)
  obtain ⟨d,hd,h⟩ := flow_near (field_smooth M hq) hp
  have hw := ((end_tendsto H.time H.continuous).prodMk_nhds hV).eventually h
  have hi : T-d < T := sub_lt_self T hd
  obtain ⟨u,hu,hs,z,hz,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT H.time)).and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hi)).and hw)).exists
  exact (sub_lt_iff_lt_add.mp hs.1).trans_le ((H.truncate hu).attach hd hz he)

end ThreeBody.Release
