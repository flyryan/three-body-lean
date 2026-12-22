module

public import Mathlib.Analysis.ODE.ExistUnique

/-! # A first exit on a common time interval

At a regular point of the vector field, a family of nearby initial conditions
shares a short existence interval. To reach a first zero, it suffices to bound
the duration of every positive arc and to keep it in a compact regular set.
-/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace ThreeBody.Release

theorem unique_regular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → X} {f g : ℝ → X} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (F (g t)) t)
    (sf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (f t))
    (sg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (g t))
    (he : f a = g a) : EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  let S := f '' Icc a b ∪ g '' Icc a b
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  have hl : LocallyLipschitzOn S F := by
    intro p hp
    have hh : ContDiffAt ℝ 1 F p := by
      rcases hp with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · exact sf t ht
      exact sg t ht
    obtain ⟨K,U,hu,hK⟩ := hh.exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hu,hK⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S)
    (fun _ _ => hK) cf (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩)
    cg (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) he

theorem flow_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∃ z : E → ℝ → E, ∀ᶠ y in 𝓝 x, z y 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z y t) ∧ HasDerivAt (z y) (F (z y t)) t ∧
        ContinuousAt (fun u => z u t) y := by
  obtain ⟨ε,he,a,r,L,K,hr,h⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨α,ha,hc⟩ := (h 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hh := closedBall_mem_nhds x (show (0:ℝ) < (r:ℝ) by exact_mod_cast hr)
  have ht : (0:ℝ) ∈ Ioo (0-ε) (0+ε) := ⟨by linarith,by linarith⟩
  have hb := prod_mem_nhds hh (Icc_mem_nhds ht.1 ht.2)
  have htend : Tendsto α (𝓝 (x,0)) (𝓝 x) := by
    have hα : α (x,0) = x := (ha x (mem_of_mem_nhds hh)).1
    simpa only [ContinuousAt,hα] using (hc (x,0) (mem_of_mem_nhds hb)).continuousAt hb
  obtain ⟨U,hU,V,hV,huv⟩ := mem_nhds_prod_iff.mp (htend.eventually hp)
  obtain ⟨l,b,h₀,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hV (isOpen_Ioo.mem_nhds ht))
  refine ⟨b/2,half_pos h₀.2,fun y t => α (y,t),?_⟩
  have hb' := ball_mem_nhds x (show (0:ℝ) < (r:ℝ) by exact_mod_cast hr)
  filter_upwards [hU,hb'] with y hy hy'
  have hb'' := mem_of_superset (isOpen_ball.mem_nhds hy') ball_subset_closedBall
  have hy'' := mem_of_mem_nhds hb''
  refine ⟨(ha y hy'').1,?_⟩
  intro t ht'
  have hv := h₁ (show t ∈ Ioo l b from
    ⟨h₀.1.trans_le ht'.1,ht'.2.trans_lt (half_lt_self h₀.2)⟩)
  refine ⟨huv (show (y,t) ∈ U ×ˢ V from ⟨hy,hv.1⟩),
    ((ha y hy'').2 t (Ioo_subset_Icc_self hv.2)).hasDerivAt (Icc_mem_nhds hv.2.1 hv.2.2),?_⟩
  have hm := prod_mem_nhds hb'' (Icc_mem_nhds hv.2.1 hv.2.2)
  have hα := (hc (y,t) (mem_of_mem_nhds hm)).continuousAt hm
  exact ContinuousAt.comp (x := y) (f := fun u : E => (u,t)) hα
    (show ContinuousAt (fun u : E => (u,t)) y by fun_prop)

theorem flow_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∃ z : E → ℝ → E, ContinuousAt (fun y => z y T) x ∧
      ∀ᶠ y in 𝓝 x, z y 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z y t) ∧ HasDerivAt (z y) (F (z y t)) t := by
  obtain ⟨T,hT,z,hz⟩ := flow_tube hf hp
  refine ⟨T,hT,z,(hz.self_of_nhds.2 T (right_mem_Icc.mpr hT.le)).2.2,?_⟩
  exact hz.mono fun y hy => ⟨hy.1,fun t ht => ⟨(hy.2 t ht).1,(hy.2 t ht).2.1⟩⟩

theorem flow_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, ∃ z : ℝ → E, z 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z t) ∧ HasDerivAt z (F (z t)) t := by
  obtain ⟨T,hT,f,_,h⟩ := flow_family hf hp
  exact ⟨T,hT,h.mono fun y hy => ⟨f y,hy⟩⟩

/-! ## Extension past an ordinary endpoint -/

section
theorem bounded_extension {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hk : IsCompact K) {P : ℝ → (ℝ → X) → Prop} {L : ℝ} {goal : Prop}
    (hi : ∃ r z, P r z)
    (hb : ∀ t z, P t z → t ≤ L ∧ z t ∈ K)
    (hl : ∀ x ∈ K, ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, ∀ t z, P t z → z t = y →
      goal ∨ ∃ w, P (t+d) w) : goal := by
  let S := {u : ℝ | ∃ z, P u z}
  have hs : S.Nonempty := hi
  have hh : BddAbove S := ⟨L,fun _ h => by obtain ⟨z,hz⟩ := h;exact (hb _ z hz).1⟩
  obtain ⟨t,_,ht,h⟩ := exists_seq_tendsto_sSup hs hh
  choose z hz using (show ∀ n, ∃ z, P (t n) z from h)
  obtain ⟨x,hx,φ,hφ,he⟩ := hk.tendsto_subseq (x := fun n => z n (t n))
    (fun n => (hb _ _ (hz n)).2)
  obtain ⟨d,hd,hl'⟩ := hl x hx
  have hm : sSup S - d < sSup S := by linarith
  obtain ⟨n,h₁,h₂⟩ := ((he.eventually hl').and
    ((ht.comp hφ.tendsto_atTop).eventually (lt_mem_nhds hm))).exists
  rcases h₁ (t (φ n)) (z (φ n)) (hz (φ n)) rfl with hg|⟨w,hw⟩
  · exact hg
  have hn := le_csSup hh (show t (φ n)+d ∈ S from ⟨w,hw⟩)
  change sSup S - d < t (φ n) at h₂
  linarith only [h₂,hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {T d t : ℝ} {z w : ℝ → E}

def splice (z w : ℝ → E) (T s : ℝ) := if s ≤ T then z s else w (s-T)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma before (z w : ℝ → E) (ht : t ≤ T) : splice z w T t = z t :=
  ite_eq_left ht

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma after (h : w 0 = z T) (ht : T ≤ t) : splice z w T t = w (t-T) := by
  rcases ht.eq_or_lt with e|e
  · subst t;rw [before z w le_rfl,sub_self,h]
  exact ite_eq_right e.not_ge

lemma splice_derivative (ht : t ∈ Icc 0 (T+d)) (h : w 0 = z T)
    (hz : ∀ u ∈ Icc 0 T, HasDerivAt z (F (z u)) u)
    (hw : ∀ u ∈ Icc 0 d, HasDerivAt w (F (w u)) u) :
    HasDerivAt (splice z w T) (F (splice z w T t)) t := by
  have hr (u : ℝ) (hu : u ∈ Icc T (T+d)) :
      HasDerivAt (fun a => w (a-T)) (F (w (u-T))) u :=
    HasDerivAt.comp_sub_const u T (hw (u-T)
      ⟨sub_nonneg.mpr hu.1,by linarith only [hu.2]⟩)
  rcases lt_trichotomy t T with h₁|h₁|h₁
  · rw [before z w h₁.le]
    exact (hz t ⟨ht.1,h₁.le⟩).congr_of_eventuallyEq
      (eventually_of_mem (ge_mem_nhds h₁) fun _ hu => before z w hu)
  · subst t
    have hl : HasDerivWithinAt (splice z w T) (F (splice z w T T)) (Iic T) T := by
      rw [before z w le_rfl]
      exact (hz T ⟨ht.1,le_rfl⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hu => before z w hu) self_mem_Iic
    have hh : HasDerivWithinAt (splice z w T) (F (splice z w T T)) (Ici T) T := by
      rw [after h le_rfl]
      exact (hr T ⟨le_rfl,ht.2⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hu => after h hu) self_mem_Ici
    exact (hl.union hh).hasDerivAt (by rw [Iic_union_Ici];exact univ_mem)
  rw [after h h₁.le]
  exact (hr t ⟨h₁.le,ht.2⟩).congr_of_eventuallyEq
    (eventually_of_mem (le_mem_nhds h₁) fun _ hu => after h hu)

end

/-! ## First exit -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {z₀ z : ℝ → E} {r T : ℝ} {g : E → ℝ} {P : E → Prop}

structure Extension (F : E → E) (g : E → ℝ) (r : ℝ) (z₀ : ℝ → E)
    (T : ℝ) (z : ℝ → E) : Prop where
  length : r ≤ T
  agrees : EqOn z z₀ (Icc 0 r)
  positive : ∀ u ∈ Icc 0 T, 0 < g (z u)
  motion : ∀ u ∈ Icc 0 T, HasDerivAt z (F (z u)) u

structure Reaches (F : E → E) (g : E → ℝ) (P : E → Prop) (r : ℝ) (z₀ : ℝ → E)
    (T : ℝ) (z : ℝ → E) : Prop where
  length : r < T
  agrees : EqOn z z₀ (Icc 0 r)
  positive : ∀ u ∈ Ico 0 T, 0 < g (z u)
  finish : g (z T) = 0
  ordinary : ∀ u ∈ Icc 0 T, P (z u)
  motion : ∀ u ∈ Icc 0 T, HasDerivAt z (F (z u)) u

/-- A single first-zero argument applies both to the area and to the
smaller of the two ordered length gaps. -/
lemma first_zero {p : ℝ → ℝ} {a b u : ℝ} (hc : ContinuousOn p (Icc a b))
    (hp : 0 < p a) (hu : u ∈ Icc a b) (hn : p u ≤ 0) :
    ∃ t ∈ Ioc a b, p t = 0 ∧ ∀ x ∈ Ico a t, 0 < p x := by
  have compact := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  obtain ⟨t,⟨ht,sign⟩,least⟩ := compact.exists_isMinOn (f := id) ⟨u,hu,hn⟩ continuousOn_id
  change p t ≤ 0 at sign
  have h : a < t := ht.1.lt_of_ne fun e => (e ▸ hp : 0 < p t).not_ge sign
  have before (x : ℝ) (hx : x ∈ Ico a t) : 0 < p x :=
    lt_of_not_ge fun he => hx.2.not_ge
      (least (show x ∈ Icc a b ∩ p ⁻¹' Iic 0 from ⟨⟨hx.1,hx.2.le.trans ht.2⟩,he⟩))
  have lim := (hc t ht).mono_of_mem_nhdsWithin
    (mem_of_superset (Ico_mem_nhdsLT h) (fun _ hw => ⟨hw.1,hw.2.le.trans ht.2⟩))
  exact ⟨t,⟨h,ht.2⟩,le_antisymm sign (ge_of_tendsto lim
    (eventually_of_mem (Ico_mem_nhdsLT h) fun _ hw => (before _ hw).le)),before⟩

lemma past_end (hr : 0 ≤ r) (hg : Continuous g) (ha : ∀ x, 0 < g x → P x)
    (H : Extension F g r z₀ T z) {d : ℝ} (hd : 0 < d)
    {w : ℝ → E} (hw : w 0 = z T)
    (he : ∀ u ∈ Icc 0 d, P (w u) ∧ HasDerivAt w (F (w u)) u) :
    (∃ s y, Reaches F g P r z₀ s y) ∨ ∃ y, Extension F g r z₀ (T+d) y := by
  let y := splice z w T
  have low := hr.trans H.length
  have high : T ≤ T+d := le_add_of_nonneg_right hd.le
  have h₀ : EqOn y z₀ (Icc 0 r) := fun u h =>
    (before z w (h.2.trans H.length)).trans (H.agrees h)
  have hy (u : ℝ) (hu : u ∈ Icc 0 (T+d)) : HasDerivAt y (F (y u)) u :=
    splice_derivative hu hw H.motion (fun s hs => (he s hs).2)
  have hp (u : ℝ) (hu : u ∈ Icc 0 T) : 0 < g (y u) := by
    rw [show y u = z u from before z w hu.2]
    exact H.positive u hu
  have hj (u : ℝ) (hu : u ∈ Icc 0 (T+d)) : P (y u) := by
    rcases le_total u T with h|h
    · exact ha _ (hp _ ⟨hu.1,h⟩)
    rw [show y u = w (u-T) from after hw h]
    exact (he _ ⟨sub_nonneg.mpr h,by linarith only [hu.2]⟩).1
  by_cases h : ∀ u ∈ Icc 0 (T+d), 0 < g (y u)
  · exact Or.inr ⟨y,H.length.trans high,h₀,h,hy⟩
  push Not at h
  obtain ⟨u,hu,hu'⟩ := h
  have hc : ContinuousOn (fun u => g (y u)) (Icc 0 (T+d)) :=
    hg.comp_continuousOn (fun s hs => (hy s hs).continuousAt.continuousWithinAt)
  obtain ⟨s,hs,hz,hb⟩ := first_zero hc (hp 0 (left_mem_Icc.mpr low)) hu hu'
  have hn : T < s := lt_of_not_ge fun h => hz.le.not_gt (hp s ⟨hs.1.le,h⟩)
  exact Or.inl ⟨s,y,H.length.trans_lt hn,h₀,hb,hz,
    fun _ h => hj _ ⟨h.1,h.2.trans hs.2⟩,fun _ h => hy _ ⟨h.1,h.2.trans hs.2⟩⟩

theorem regular_exit [CompleteSpace E] (hr : 0 ≤ r) (hg : Continuous g)
    (ha : ∀ x, 0 < g x → P x) (H : Extension F g r z₀ r z₀)
    {K : Set E} (hk : IsCompact K) {L : ℝ}
    (hb : ∀ T z, Extension F g r z₀ T z → T ≤ L ∧ z T ∈ K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 F x)
    (hp : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P y) :
    ∃ T z, Reaches F g P r z₀ T z := by
  refine bounded_extension hk ⟨r,z₀,H⟩ hb ?_
  intro x hx
  obtain ⟨d,hd,hd'⟩ := flow_near (hf x hx) (hp x hx)
  refine ⟨d,hd,?_⟩
  filter_upwards [hd'] with y hy
  obtain ⟨w,hw,he⟩ := hy
  intro t u hu hu'
  exact past_end hr hg ha hu hd (hw.trans hu'.symm) he

end ThreeBody.Release
