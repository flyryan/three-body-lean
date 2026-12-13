module

public import ThreeBody.ScalarDeadline

/-! # Strict deadlines for noncollinear motion with zero total angular momentum -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E} {b : E}

lemma coeff_cont {f g h : ℝ → E} {S : Set ℝ} (cf : ContinuousOn f S)
    (cg : ContinuousOn g S) (ch : ContinuousOn h S) (hp : ∀ t ∈ S, 0 < area2 (f t) (g t)) :
    ContinuousOn (fun s => coeff (f s) (g s) (h s)) S :=
  (((cg.norm.pow 2).mul (ch.inner (𝕜 := ℝ) cf)).sub
    ((cf.inner (𝕜 := ℝ) cg).mul (ch.inner (𝕜 := ℝ) cg))).div
    (((cf.norm.pow 2).mul (cg.norm.pow 2)).sub ((cf.inner (𝕜 := ℝ) cg).pow 2))
    (fun u hu => (hp u hu).ne')

lemma axes_cont (M : Masses) {S : Set ℝ} (hq : ContinuousOn q S) :
    ContinuousOn (fun u => x (q u)) S ∧ ContinuousOn (fun u => y M (q u)) S := by
  have hx := hq.snd.snd.sub hq.snd.fst
  exact ⟨hx,((hq.fst.sub hq.snd.fst).const_smul _).sub (hx.const_smul _)⟩

theorem two_clocks (H : Segment M T q v) :
    Expires (fun u => A M (q u) (v u)) T ∧ Expires (fun u => C M (q u) (v u)) T := by
  obtain ⟨hx,hy⟩ := axes_cont M H.positions
  obtain ⟨hv,hw⟩ := axes_cont M H.velocities
  have hp (u : ℝ) (hu : u ∈ Ico 0 T) := positive M (H.rank u hu)
  have hh (u : ℝ) := mul_nonneg (mass_pos M).le (sq_nonneg (B M (q u) (v u)))
  refine ⟨⟨coeff_cont hx hy hv hp,?_⟩,
    ⟨coeff_cont hy hx hw (fun u hu => by rw [swap_area]; exact hp u hu),?_⟩⟩
  · intro u hu
    refine ⟨_,base_riccati H hu,?_⟩
    linarith only [(force_signs M (H.rank u (Ioo_subset_Ico_self hu))).1,hh u]
  intro u hu
  refine ⟨_,apex_riccati H hu,?_⟩
  linarith only [(force_signs M (H.rank u (Ioo_subset_Ico_self hu))).2,hh u]

theorem direct_deadlines (H : Collapse M Q b T V) :
    (A M Q V < 0 → T < -(A M Q V)⁻¹) ∧ (C M Q V < 0 → T < -(C M Q V)⁻¹) := by
  obtain ⟨_,q,v,G,rfl,rfl⟩ := H
  obtain ⟨ha,hc⟩ := two_clocks (of_fall G)
  have h₀ := left_mem_Ico.mpr G.time
  exact ⟨fun h => by simpa using ha.deadline h₀ h,fun h => by simpa using hc.deadline h₀ h⟩

theorem Drop.rates_negative (H : Drop M T q v) (ht : t ∈ Ioc 0 T) :
    A M (q t) (v t) < 0 ∧ C M (q t) (v t) < 0 := by
  have ha : StrictAntiOn (fun u => A M (q u) (v u)) (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu => (H.coefficients hu).1.continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro u hu
    obtain ⟨_,hd,hh⟩ := (two_clocks H.segment).1.2 u hu
    rw [hd.deriv]
    exact hh.trans_le (neg_nonpos.mpr (sq_nonneg _))
  have hc : StrictAntiOn (fun u => C M (q u) (v u)) (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu => (H.coefficients hu).2.2.continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro u hu
    obtain ⟨_,hd,hh⟩ := (two_clocks H.segment).2.2 u hu
    rw [hd.deriv]
    exact hh.trans_le (neg_nonpos.mpr (sq_nonneg _))
  have h₀ := left_mem_Icc.mpr H.time.le
  have hh := Ioc_subset_Icc_self ht
  simpa [H.rest,A,C,coeff,y,x,rightGap] using
    And.intro (ha h₀ hh ht.1) (hc h₀ hh ht.1)

/-- Use any positive-time observation of a release to bound the end of
every regular noncollinear continuation. -/
theorem Drop.deadline (H : Drop M T q v) (ht : t ∈ Ioc 0 T) :
    T < t-(A M (q t) (v t))⁻¹ := by
  have ha := (H.rates_negative ht).1
  rcases ht.2.eq_or_lt with he|he
  · linarith only [he,inv_lt_zero.mpr ha]
  exact (two_clocks H.segment).1.deadline ⟨ht.1.le,he⟩ ha

end ThreeBody.Release
