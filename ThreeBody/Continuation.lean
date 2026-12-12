module

public import ThreeBody.Join

/-! # Extending a full-rank endpoint by a classical initial value problem -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : Path E} {T S : ℝ} {ι : Type*} [Fintype ι] {D : Euler ι}

lemma motion_of_state (hT : 0 < T) (hx : P.x 0 = 0) (hy : P.y 0 = 0)
    (hc : ContinuousOn P.x (Icc 0 T)) (hc' : ContinuousOn P.y (Icc 0 T))
    (reg : ∀ t ∈ Ioo 0 T, D.Regular (P.x t) (P.y t))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt P.state (D.field 0 1 (P.state t)) t)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (hz : P.energy2 s = 2*D.V (P.x s) (P.y s)) :
    Motion D T P := by
  have h (t : ℝ) (ht : t ∈ Ioo 0 T) : Dynamics D 0 1 P t := by
    apply Dynamics.of_state _ (hd t ht)
    intro i
    rw [Euler.distSq,zero_add]
    exact sq_pos_of_pos (reg t ht i)
  refine ⟨hT,hx,hy,hc,hc',reg,fun _ ht => (h _ ht).dx,fun _ ht => (h _ ht).dy,?_,?_,?_⟩
  · intro t ht; simpa only [D.matrix_zero] using (h t ht).dv
  · intro t ht; simpa only [D.matrix_zero] using (h t ht).dw
  intro t ht
  have he := const_open (fun u hu => (h u hu).energy) ht hs
  rw [D.soft_zero,D.soft_zero,one_mul,one_mul,hz,sub_self] at he
  exact sub_eq_zero.mp he

def gram (p : Phase E) := ‖p.1.1‖^2 * ‖p.1.2‖^2 - ⟪p.1.1,p.1.2⟫^2

lemma gram_continuous : Continuous (gram (E := E)) := by unfold gram; fun_prop

lemma splice_at {F : Type*} [TopologicalSpace F] {f g : ℝ → F}
    (hl : Tendsto f (𝓝[<] T) (𝓝 (g T))) (hr : ContinuousAt g T) :
    ContinuousAt (fun u => if u < T then f u else g u) T := by
  rw [ContinuousAt,ite_eq_right (lt_irrefl T)]
  apply Tendsto.piecewise (s := Iio T) hl
  exact hr.mono_left inf_le_left

namespace Motion
variable (H : Motion D T P) (U : Unaligned P T)
include H U

theorem prolong [CompleteSpace E] (hp : 0 < P.detGram T) :
    ∃ S > T, ∃ Q, Motion D S Q ∧ Unaligned Q S ∧ EqOn Q.state P.state (Ioo 0 T) := by
  have hr : D.Regular (P.x T) (P.y T) := regular_rank hp
  obtain ⟨v,w,hv⟩ := H.terminal_state hr
  let p : Phase E := ((P.x T,P.y T),(v,w))
  have hf : ContDiffAt ℝ 1 (D.field 0 1) p := regular_smooth D hr
  obtain ⟨f,he,ε,hε,hd⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ T
  have hte : T ∈ Ioo (T-ε) (T+ε) := ⟨sub_lt_self _ hε,lt_add_of_pos_right _ hε⟩
  have hc := (hd T hte).continuousAt
  have hh : ∀ᶠ t in 𝓝 T, 0 < gram (f t) ∧ t ∈ Ioo (T-ε) (T+ε) :=
    ((gram_continuous.continuousAt.comp hc).eventually (lt_mem_nhds
      (show 0 < gram (f T) by rw [he]; exact hp))).and
        (eventually_mem_set.mpr (Ioo_mem_nhds hte.1 hte.2))
  obtain ⟨l,r,ht,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  obtain ⟨S,hS,hS'⟩ := exists_between ht.2
  have hi (t : ℝ) (ht' : t ∈ Icc T S) : 0 < gram (f t) ∧ t ∈ Ioo (T-ε) (T+ε) :=
    hsub (show t ∈ Ioo l r from ⟨ht.1.trans_le ht'.1,ht'.2.trans_lt hS'⟩)
  let q (u : ℝ) := if u < T then P.state u else f u
  let Q := Path.ofState q
  have hleft {t : ℝ} (h : t < T) : q =ᶠ[𝓝 t] P.state := by
    filter_upwards [gt_mem_nhds h] with u hu
    exact ite_eq_left hu
  have hright {t : ℝ} (h : T < t) : q =ᶠ[𝓝 t] f := by
    filter_upwards [lt_mem_nhds h] with u hu
    exact ite_eq_right (not_lt_of_ge (le_of_lt hu))
  have hd' (t : ℝ) (h : t ∈ Ioc 0 S) (hn : t ≠ T) :
      HasDerivAt q (D.field 0 1 (q t)) t := by
    rcases hn.lt_or_gt with h'|h'
    · rw [(hleft h').eq_of_nhds]
      exact (H.state_deriv t ⟨h.1,h'⟩).congr_of_eventuallyEq (hleft h')
    · rw [(hright h').eq_of_nhds]
      exact (hd t (hi t ⟨h'.le,h.2⟩).2).congr_of_eventuallyEq (hright h')
  have hcont (t : ℝ) (h : t ∈ Ioc 0 S) : ContinuousAt q t := by
    by_cases ht' : t = T
    · subst t
      apply splice_at _ hc
      rw [he]; exact hv
    exact (hd' t h ht').continuousAt
  have hU : Unaligned Q S := by
    intro t ht'
    change 0 < gram (q t)
    rcases lt_or_ge t T with h|h
    · rw [(hleft h).eq_of_nhds]; exact U t ⟨ht'.1,h⟩
    · rw [show q t = f t from ite_eq_right (not_lt_of_ge h)]
      exact (hi t ⟨h,ht'.2.le⟩).1
  have hreg (t : ℝ) (ht' : t ∈ Ioo 0 S) : D.Regular (Q.x t) (Q.y t) :=
    regular_rank (hU t ht')
  have hfield : ContinuousOn (fun t => D.field 0 1 (q t)) (Ioo 0 S) := by
    intro t ht'
    have hr' : D.Regular (q t).1.1 (q t).1.2 := hreg t ht'
    exact ((regular_smooth D hr').continuousAt.comp
      (hcont t (Ioo_subset_Ioc_self ht'))).continuousWithinAt
  have hall (t : ℝ) (h : t ∈ Ioo 0 S) : HasDerivAt q (D.field 0 1 (q t)) t := by
    by_cases ht' : t = T
    · subst t
      exact fill_derivative h (fun u hu => (hcont u (Ioo_subset_Ioc_self hu)).continuousWithinAt)
        hfield (fun u hu => hd' u (Ioo_subset_Ioc_self hu))
    exact hd' t (Ioo_subset_Ioc_self h) ht'
  have hpos : ContinuousOn (fun t => (q t).1) (Icc 0 S) := by
    intro t ht'
    rcases ht'.1.eq_or_lt with h|h
    · subst t
      have h' : Tendsto (fun t => (q t).1) (𝓝[>] (0:ℝ)) (𝓝 (q 0).1) := by
        rw [(hleft H.time).eq_of_nhds]
        apply ((start_tendsto H.time H.xc).prodMk_nhds (start_tendsto H.time H.yc)).congr'
        filter_upwards [Ioo_mem_nhdsGT H.time] with u hu
        exact congrArg Prod.fst (show P.state u = q u from (ite_eq_left hu.2).symm)
      have hp' : ContinuousWithinAt (fun t => (q t).1) (Ioi 0) 0 := h'
      have hh' := hp'.insert
      apply hh'.mono
      intro u hu
      rcases hu.1.eq_or_lt with h|h
      · exact Or.inl h.symm
      · exact Or.inr h
    exact (hcont t ⟨h,ht'.2⟩).fst.continuousWithinAt
  obtain ⟨u,hu,hu'⟩ := exists_between H.time
  have hq (t : ℝ) (h : t < T) : Q.state t = P.state t := (hleft h).eq_of_nhds
  refine ⟨S,hS,Q,?_,hU,fun t h => hq t h.2⟩
  have hzero := hq 0 H.time
  have hu0 := hq u hu'
  simp only [Path.state,Prod.mk.injEq] at hzero hu0
  apply motion_of_state (H.time.trans hS) (hzero.1.1.trans H.x0) (hzero.1.2.trans H.y0)
    hpos.fst hpos.snd hreg hall (show u ∈ Ioo 0 S from ⟨hu,hu'.trans hS⟩)
  rw [Path.energy2,hu0.1.1,hu0.1.2,hu0.2.1,hu0.2.2]
  exact H.zero u ⟨hu,hu'⟩

end Motion

end ThreeBody
