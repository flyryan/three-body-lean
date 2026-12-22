module

public import Alignment.Continuation

/-! # What the launch inequalities imply -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

def ordered (M : Masses) (X : Bodies Plane) :=
  ∃ T q v, q 0 = X ∧ FirstLine M T q v ∧ ∀ t ∈ Icc 0 T, SameOrder X (q t)

lemma compare {X Y : Bodies Plane} (x : sorted X) (y : sorted Y) : SameOrder X Y := by
  have step {Z : Bodies Plane} (z : sorted Z) :=
    (B_pos.mp z.2).trans (A_pos.mp z.1)
  exact ⟨mul_pos_of_neg_of_neg (neg_pos.mp x.1) (neg_pos.mp y.1),
    mul_pos_of_neg_of_neg (sub_neg.mpr (B_pos.mp x.2)) (sub_neg.mpr (B_pos.mp y.2)),
    mul_pos (sub_pos.mpr (step x)) (sub_pos.mpr (step y))⟩

theorem finish (H : Drop M s q v) (hσ : σ^2 = 1) (hm : heavy M)
    (hS : ∀ u ∈ Icc 0 s, 0 < S σ (q u)) (hc : strict σ (q s) (v s)) :
    Lands M (q 0) ∧ (sorted (q 0) → ordered M (q 0)) := by
  obtain ⟨T,z,L⟩ := reaches H hσ hm hS hc
  let p := fun t => (z t).1
  let w := fun t => (z t).2
  have h₀ : z 0 = (q 0,v 0) := L.agrees (left_mem_Icc.mpr H.time.le)
  have h₁ : z s = (q s,v s) := L.agrees (right_mem_Icc.mpr H.time.le)
  have hp : p 0 = q 0 := congrArg Prod.fst h₀
  have ha : Arc M σ T p w :=
    ⟨L.ordinary,fun u hu => (L.motion u hu).fst,fun u hu => (L.motion u hu).snd,L.positive⟩
  have he : FirstLine M T p w := by
    refine ⟨H.time.trans L.length,(congrArg Prod.snd h₀).trans H.rest,L.ordinary,
      ha.speed,ha.newton,fun u hu => oriented hσ (ha.positive u hu),?_⟩
    rw [← square hσ,show S σ (p T) = 0 from L.finish]
    norm_num
  constructor
  · have hd : strict σ (p s) (w s) := by unfold p w; rw [h₁];exact hc
    have hs := ha.keep hm H.time.le hd.1 (.inr hd.2.1) T (right_mem_Icc.mpr L.length.le)
    have h := A_pos.mp hs.1
    exact ⟨T,p,w,hp,he,middle_of_largest (he.ordinary T (right_mem_Icc.mpr he.time.le))
      he.finish h.le ((B_pos.mp hs.2).trans h).le⟩
  intro ho
  exact ⟨T,p,w,hp,he,fun t ht => compare ho
    (ha.keep hm le_rfl (hp.symm ▸ ho) (.inl he.rest) t ht)⟩

lemma commit (H : Drop M T q v) (hm : heavy M)
    (hS : ∀ u ∈ Icc 0 T, 0 < S σ (q u))
    (ho : ∀ t ∈ Ioc 0 T, sorted (q t)) : strict σ (q T) (v T) := by
  have L := arc H hS
  have h := fun t (ht : t ∈ Ioo 0 T) => ho t (Ioo_subset_Ioc_self ht)
  have grow := (L.time hm le_rfl H.time (hS T (right_mem_Icc.mpr H.time.le))
    (.inl H.rest) h).1
  have zero : closing σ (q 0) (v 0) = 0 := by simp [H.rest,closing,R,rightGap,det]
  exact ⟨ho T (right_mem_Ioc.mpr H.time),(L.gain hm le_rfl le_rfl H.time h (.inl H.rest)).1,
    zero ▸ grow⟩

/-- If a largest mass lies opposite the intermediate side, there is
a first ordinary alignment and the entire strict side order persists. -/
theorem launch (M : Masses) (hQ : triangle Q) (hm : heavy M) (ho : sorted Q) :
    ordered M Q := by
  obtain ⟨σ,hσ,hs⟩ := orientation hQ
  let p := fun z : State Plane => 0 < S σ z.1
  have near : ∀ᶠ z in 𝓝 (Q,(0 : Bodies Plane)), p z :=
    (show Continuous (signed σ) by unfold signed S det leftGap rightGap;fun_prop).continuousAt.eventually
      (lt_mem_nhds hs)
  obtain ⟨T,hT,f,_,hf⟩ := continuous_release M hQ near
  obtain ⟨he,H,hS⟩ := hf.self_of_nhds
  have hi := (arc H hS).keep hm le_rfl (by rw [he];exact ho) (.inl H.rest)
  have hc := commit H hm hS fun t ht => hi t (Ioc_subset_Icc_self ht)
  rw [← he] at ho ⊢
  exact (finish H hσ hm hS hc).2 ho

/-! ## A small change of the apex -/

lemma strict_near (z : State Plane) (hS : 0 < S σ z.1) (h : strict σ z.1 z.2) :
    ∀ᶠ y in 𝓝 z, strict σ y.1 y.2 := by
  have pos {f : State Plane → ℝ} (a : 0 < f z) (hc : ContinuousAt f z) :
      ∀ᶠ y in 𝓝 z, 0 < f y := hc.eventually (lt_mem_nhds a)
  obtain ⟨⟨ha,hb⟩,⟨hp,hj,hk,hr⟩,hc⟩ := h
  have ht : ContinuousAt (fun y : State Plane => closing σ y.1 y.2) z := by
    unfold closing
    exact ContinuousAt.div (by unfold R leftGap rightGap det;fun_prop)
      (by unfold S leftGap rightGap det;fun_prop) hS.ne'
  simp only [strict,sorted,inward,eventually_and]
  refine ⟨⟨pos ha ?_,pos hb ?_⟩,⟨pos hp ?_,pos hj ?_,pos hk ?_,pos hr ?_⟩,pos hc ht⟩
  all_goals simp only [A,B,gap,d12,d13,J,K,P,cycle,leftGap,rightGap,det]; fun_prop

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
  have c : ∀ᶠ z : State Plane in 𝓝 (Q,0), curvature M z.1 z.2 < 0 :=
    (curvature_cont M hq 0).eventually (gt_mem_nhds (break_tie hq he hb h₂))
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
