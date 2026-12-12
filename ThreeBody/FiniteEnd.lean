module

public import ThreeBody.Crossing
public import ThreeBody.Growth

/-! # A finite maximal interval has a well-defined terminal configuration -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : Path E} {T : ℝ}
variable {ι : Type*} [Fintype ι] {D : Euler ι}

lemma start_tendsto {F : Type*} [TopologicalSpace F] {a b : ℝ} {f : ℝ → F}
    (hab : a < b) (hc : ContinuousOn f (Icc a b)) :
    Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
  (hc a (left_mem_Icc.mpr hab.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self))

omit [InnerProductSpace ℝ E] in
lemma register_end [CompleteSpace E] {s C : ℝ} (hs : s < T) (hc : 0 < C) (x : ℝ → E)
    (h : ∀ a b, s ≤ a → b < T → a < b → ‖x b - x a‖^2 ≤ (b-a)*C) :
    ∃ l, Tendsto x (𝓝[<] T) (𝓝 l) := by
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  let r := max s (T - ε^2/C)
  have hr : r < T := max_lt hs (sub_lt_self _ (by positivity))
  refine ⟨x '' Ioo r T,image_mem_map (Ioo_mem_nhdsLT hr),?_⟩
  have hh {a b : ℝ} (ha : a ∈ Ioo r T) (hb : b ∈ Ioo r T) (hab : a < b) :
      dist (x b) (x a) < ε := by
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    refine (h a b ((le_max_left _ _).trans ha.1.le) hb.2 hab).trans_lt ?_
    rw [← lt_div_iff₀ hc]
    linarith only [(le_max_right _ _).trans_lt ha.1,hb.2]
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rcases lt_trichotomy a b with h|h|h
  · rw [dist_comm]; exact hh ha hb h
  · rw [h,dist_self]; exact hε
  · exact hh hb ha h

lemma Motion.congr (H : Motion D T P) (hx : EqOn Q.x P.x (Icc 0 T))
    (hy : EqOn Q.y P.y (Icc 0 T)) (hv : EqOn Q.v P.v (Ioo 0 T))
    (hw : EqOn Q.w P.w (Ioo 0 T)) : Motion D T Q := by
  have he {f g : ℝ → E} (h : EqOn f g (Ioo 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
      f =ᶠ[𝓝 t] g := Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun _ hu => h hu)
  have hx' := hx.mono Ioo_subset_Icc_self
  have hy' := hy.mono Ioo_subset_Icc_self
  have h0 := left_mem_Icc.mpr H.time.le
  refine ⟨H.time,(hx h0).trans H.x0,(hy h0).trans H.y0,H.xc.congr hx,H.yc.congr hy,?_,?_,?_,?_,?_,?_⟩
  · intro t ht; rw [hx' ht,hy' ht]; exact H.reg t ht
  · intro t ht; rw [hv ht]; exact (H.dx t ht).congr_of_eventuallyEq (he hx' ht)
  · intro t ht; rw [hw ht]; exact (H.dy t ht).congr_of_eventuallyEq (he hy' ht)
  · intro t ht; rw [hx' ht,hy' ht]; exact (H.dv t ht).congr_of_eventuallyEq (he hv ht)
  · intro t ht; rw [hx' ht,hy' ht]; exact (H.dw t ht).congr_of_eventuallyEq (he hw ht)
  · intro t ht; rw [hx' ht,hy' ht,Path.energy2,hv ht,hw ht]; exact H.zero t ht

/-- The values P(T) are deliberately ignored. -/
structure Prefix (T : ℝ) (P : Path E) : Prop where
  pos : 0 < T
  piece : ∀ b ∈ Ioo 0 T, Motion equal b P ∧ Unaligned P b

namespace Prefix
variable (H : Prefix T P)
include H

lemma r_bound {s : ℝ} (hs : s ∈ Ioo 0 T) (a b : ℝ) (hsa : s ≤ a)
    (hb : b < T) (hab : a < b) :
    ‖P.x b-P.x a‖^2 + ‖P.y b-P.y a‖^2 ≤ (b-a)*(2*(T*P.I s/s^2)) := by
  obtain ⟨c,hbc,hc⟩ := exists_between hb
  obtain ⟨G,U⟩ := H.piece c ⟨hs.1.trans_le (hsa.trans (hab.trans hbc).le),hc⟩
  have ha := hs.1.trans_le hsa
  have hl := G.chord_open ha hbc hab
  have hh := G.radial_growth U hs.1 hbc (hsa.trans hab.le)
  have hI := G.I_pos ⟨hs.1,hsa.trans_lt (hab.trans hbc)⟩
  have hu : P.radial b - P.radial a ≤ T*P.I s/s^2 :=
    (sub_le_self _ (G.radial_pos ⟨ha,hab.trans hbc⟩).le).trans
      (hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb.le hI.le) (sq_nonneg _)))
  linarith only [hl,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hab.le)]

lemma obtain_end [CompleteSpace E] :
    ∃ x y, Tendsto P.x (𝓝[<] T) (𝓝 x) ∧ Tendsto P.y (𝓝[<] T) (𝓝 y) := by
  obtain ⟨s,hs,hsT⟩ := exists_between H.pos
  obtain ⟨b,hsb,hb⟩ := exists_between hsT
  have hi := (H.piece b ⟨hs.trans hsb,hb⟩).1.I_pos ⟨hs,hsb⟩
  have ht := H.pos
  have hc : 0 < 2*(T*P.I s/s^2) := by positivity
  have hu := H.r_bound ⟨hs,hsT⟩
  obtain ⟨x,hx⟩ := register_end hsT hc P.x (fun a b h h' h'' =>
    (le_add_of_nonneg_right (sq_nonneg _)).trans (hu a b h h' h''))
  obtain ⟨y,hy⟩ := register_end hsT hc P.y (fun a b h h' h'' =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans (hu a b h h' h''))
  exact ⟨x,y,hx,hy⟩

lemma position {x : ℝ → E} (hc : ∀ b ∈ Ioo 0 T, ContinuousOn x (Icc 0 b))
    {z : E} (hz : Tendsto x (𝓝[<] T) (𝓝 z)) :
    ∃ y, ContinuousOn y (Icc 0 T) ∧ EqOn y x (Ico 0 T) := by
  have hi : ContinuousOn x (Ioo 0 T) := by
    intro t ht
    obtain ⟨b,hb,hb'⟩ := exists_between ht.2
    exact ((hc b ⟨ht.1.trans hb,hb'⟩).continuousAt
      (Icc_mem_nhds ht.1 hb)).continuousWithinAt
  obtain ⟨s,hs,hsT⟩ := exists_between H.pos
  have h0 := start_tendsto hs (hc s ⟨hs,hsT⟩)
  have hh := continuousOn_Icc_extendFrom_Ioo hi h0 hz
  have he := extendFrom_extends hi
  refine ⟨_,hh,?_⟩
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    apply tendsto_nhds_unique (start_tendsto H.pos hh)
    apply h0.congr'
    filter_upwards [Ioo_mem_nhdsGT H.pos] with u hu
    exact (he _ hu).symm
  · exact he _ ⟨h,ht.2⟩

theorem close [CompleteSpace E] :
    ∃ Q, Motion equal T Q ∧ Unaligned Q T ∧ EqOn Q.state P.state (Ioo 0 T) := by
  obtain ⟨_,_,hx,hy⟩ := H.obtain_end
  obtain ⟨x,hcx,ex⟩ := H.position (fun _ h => (H.piece _ h).1.xc) hx
  obtain ⟨y,hcy,ey⟩ := H.position (fun _ h => (H.piece _ h).1.yc) hy
  let Q : Path E := ⟨x,y,P.v,P.w⟩
  have hm (b : ℝ) (hb : b ∈ Ioo 0 T) : Motion equal b Q ∧ Unaligned Q b := by
    obtain ⟨G,U⟩ := H.piece b hb
    have h : Icc 0 b ⊆ Ico 0 T := fun _ hu => ⟨hu.1,hu.2.trans_lt hb.2⟩
    refine ⟨G.congr (ex.mono h) (ey.mono h) (fun _ _ => rfl) (fun _ _ => rfl),?_⟩
    intro t ht
    have ht' := h (Ioo_subset_Icc_self ht)
    simp only [Q,Path.detGram,ex ht',ey ht']
    exact U t ht
  have hh (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ b, t ∈ Ioo 0 b ∧ Motion equal b Q ∧ Unaligned Q b := by
    obtain ⟨b,hb,hb'⟩ := exists_between ht.2
    exact ⟨b,⟨ht.1,hb⟩,hm b ⟨ht.1.trans hb,hb'⟩⟩
  obtain ⟨s,hs,hsT⟩ := exists_between H.pos
  have Hs := (hm s ⟨hs,hsT⟩).1
  refine ⟨Q,⟨H.pos,Hs.x0,Hs.y0,hcx,hcy,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro t ht; obtain ⟨b,h,G,_⟩ := hh t ht; exact G.reg t h
  · intro t ht; obtain ⟨b,h,G,_⟩ := hh t ht; exact G.dx t h
  · intro t ht; obtain ⟨b,h,G,_⟩ := hh t ht; exact G.dy t h
  · intro t ht; obtain ⟨b,h,G,_⟩ := hh t ht; exact G.dv t h
  · intro t ht; obtain ⟨b,h,G,_⟩ := hh t ht; exact G.dw t h
  · intro t ht; obtain ⟨b,h,G,_⟩ := hh t ht; exact G.zero t h
  · intro t ht; obtain ⟨b,h,_,U⟩ := hh t ht; exact U t h
  intro t ht
  have h := Ioo_subset_Ico_self ht
  simp only [Q,Path.state,ex h,ey h]

end Prefix

end ThreeBody
