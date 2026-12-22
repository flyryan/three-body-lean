module

public import SideOrder.Finish

/-! # Moving away from equal arms -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

lemma strict_near (z : State Plane) (hS : 0 < S σ z.1) (h : strict σ z.1 z.2) :
    ∀ᶠ y in 𝓝 z, strict σ y.1 y.2 := by
  have pos (f : State Plane → ℝ) (a : 0 < f z) (hc : Continuous f) :
      ∀ᶠ y in 𝓝 z, 0 < f y := hc.continuousAt.eventually (lt_mem_nhds a)
  obtain ⟨⟨ha,hb⟩,⟨hp,hj,hk,hr⟩,hc⟩ := h
  have ha' := pos (fun y => A y.1) ha (by unfold A;exact gap_cont.comp continuous_fst |>.neg)
  have hb' := pos (fun y => B y.1) hb (by unfold B gap d12 d13 cycle; fun_prop)
  have hp' := pos (fun y => -P σ y.1 y.2) hp (by unfold P rightGap det;fun_prop)
  have hj' := pos (fun y => -J σ y.1 y.2) hj (by unfold J P cycle rightGap det;fun_prop)
  have hk' := pos (fun y => J σ y.1 y.2 + K σ y.1 y.2) hk
    (by unfold J P K cycle leftGap rightGap det;fun_prop)
  have hr' := pos (fun y => K σ y.1 y.2 + P σ y.1 y.2) hr
    (by unfold K P leftGap rightGap det;fun_prop)
  have hlim : ContinuousAt (fun y : State Plane => closing σ y.1 y.2) z := by
    unfold closing
    exact ContinuousAt.div (by unfold R leftGap rightGap det;fun_prop)
      (by unfold S leftGap rightGap det;fun_prop) hS.ne'
  exact (ha'.and hb').and ((hp'.and (hj'.and (hk'.and hr'))).and
    (hlim.eventually (lt_mem_nhds hc)))

lemma break_tie (hq : triangle Q) (he : gap Q = 0) (hb : d23 Q < d12 Q)
    (hm : M.m₂ < M.m₃) : curvature M Q 0 < 0 := by
  obtain ⟨ha,hb',hc⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have eq : ‖Q.2.1-Q.1‖ = ‖Q.2.2-Q.1‖ :=
    le_antisymm (le_of_sq_le_sq (sub_eq_zero.mp he).le hc.le)
      (le_of_sq_le_sq (sub_eq_zero.mp he).ge ha.le)
  have lt := lt_of_pow_lt_pow_left₀ 2 ha.le hb
  rw [equal_arms M eq]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos M.grav (sub_pos.mpr hm)) (sq_pos_of_pos hb'))
    (sub_neg.mpr ((inv_lt_inv₀ (pow_pos ha 3) (pow_pos hb' 3)).mpr
      (pow_lt_pow_left₀ lt hb'.le (by decide))))

lemma departure (H : Drop M T q v) (he : gap (q 0) = 0)
    (hc : ∀ t ∈ Icc 0 T, curvature M (q t) (v t) < 0) (ht : t ∈ Ioc 0 T) :
    0 < A (q t) := by
  have hr (u : ℝ) (hu : u ∈ Ioo 0 t) : 0 < -rate (q u) (v u) := by
    have h : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right (hu.2.le.trans ht.2)
    have hw := grow hu.1 (fun w hw => (H.rate_deriv (h hw)).neg)
      (fun w hw => neg_pos.mpr (hc w (h (Ioo_subset_Icc_self hw))))
    simpa only [Pi.neg_apply,H.rest,rate_rest,neg_zero] using hw
  have h := grow ht.1 (fun u hu => A_deriv (H.speed u ⟨hu.1,hu.2.trans ht.2⟩)) hr
  simpa only [A,he,neg_zero] using h

def early (M : Masses) (σ : ℝ) (z : State Plane) :=
  0 < S σ z.1 ∧ 0 < B z.1 ∧ curvature M z.1 z.2 < 0

lemma rest_near (hq : triangle Q) (he : gap Q = 0) (hb : d23 Q < d12 Q)
    (h₂ : M.m₂ < M.m₃) (h₀ : 0 < S σ Q) : ∀ᶠ z in 𝓝 (Q,0), early M σ z := by
  have hs : Continuous (signed σ) := by unfold signed S leftGap rightGap det;fun_prop
  have hB : Continuous (fun z : State Plane => B z.1) := by unfold B gap d12 d13 cycle; fun_prop
  have a : ∀ᶠ z : State Plane in 𝓝 (Q,0), 0 < signed σ z :=
      hs.continuousAt.eventually (lt_mem_nhds h₀)
  have b : ∀ᶠ z : State Plane in 𝓝 (Q,0), 0 < B z.1 :=
      hB.continuousAt.eventually (lt_mem_nhds (B_pos.mpr hb))
  have c : ∀ᶠ z : State Plane in 𝓝 (Q,0), curvature M z.1 z.2 < 0 := (curvature_cont M hq 0).eventually (gt_mem_nhds (break_tie hq he hb h₂))
  exact a.and (b.and c)

lemma at_time (H : Drop M T q v) (he : gap (q 0) = 0)
    (hm : heavy M) (hu : ∀ u ∈ Icc 0 T, early M σ (q u,v u)) :
    strict σ (q T) (v T) := by
  refine commit H hm (fun u h => (hu u h).1) ?_
  intro u h
  exact ⟨departure H he (fun w hw => (hu w hw).2.2) h,(hu u (Ioc_subset_Icc_self h)).2.1⟩

theorem neighborhood (hq : triangle Q) (he : gap Q = 0) (hb : d23 Q < d12 Q)
    (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃) : ∀ᶠ X in 𝓝 Q, Lands M X := by
  obtain ⟨σ,hσ,h₀⟩ := orientation hq
  have hm : heavy M := ⟨h₁,h₂.le⟩
  obtain ⟨T,hT,f,hf,h⟩ := continuous_release M hq (rest_near hq he hb h₂ h₀)
  obtain ⟨eq,H,hu⟩ := h.self_of_nhds
  have ha := at_time (σ := σ) H (by rw [eq];exact he) hm hu
  have near := strict_near (σ := σ) (f Q T) ((hu T (right_mem_Icc.mpr hT.le)).1) ha
  have close : ∀ᶠ X in 𝓝 Q, strict σ (f X T).1 (f X T).2 := hf.eventually near
  filter_upwards [h,close] with X hx hw
  rw [← hx.1]
  exact (finish hx.2.1 hσ hm (fun u hh => (hx.2.2 u hh).1) hw).1

end ThreeBody.Release.Planar
