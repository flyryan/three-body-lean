module

public import Alignment.Determinants

/-! # Preservation of the order, including the first zero of area -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

/-- The side opposite a largest mass is to be of intermediate length. -/
def heavy (M : Masses) := M.m₁ ≤ M.m₃ ∧ M.m₂ ≤ M.m₃
def sorted (Q : Bodies Plane) := 0 < A Q ∧ 0 < B Q
def inward (σ : ℝ) (Q V : Bodies Plane) :=
  0 < -P σ Q V ∧ 0 < -J σ Q V ∧ 0 < J σ Q V + K σ Q V ∧ 0 < K σ Q V + P σ Q V

/-- Allow an alignment at the right endpoint. -/
structure Arc (M : Masses) (σ T : ℝ) (q v : ℝ → Bodies Plane) : Prop where
  free : ∀ t ∈ Icc 0 T, Sundman.ordinary (q t)
  speed : ∀ t ∈ Icc 0 T, HasDerivAt q (v t) t
  newton : ∀ t ∈ Icc 0 T, HasDerivAt v (M.accel (q t)) t
  positive : ∀ t ∈ Ico 0 T, 0 < S σ (q t)

lemma grow {f d : ℝ → ℝ} (h : s < t)
    (hf : ∀ u ∈ Icc s t, HasDerivAt f (d u) u)
    (hd : ∀ u ∈ Ioo s t, 0 < d u) : f s < f t := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f d h
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => hf u (Ioo_subset_Icc_self hu))
  have hpos := hd c hc
  rwa [he,lt_div_iff₀ (sub_pos.mpr h),zero_mul,sub_pos] at hpos

/-- While the sides are in order, Newton's equations sign the four
combinations that occur in the two Wronskians. We also retain the increase
in −P for the collision estimate. -/
lemma Arc.gain (H : Arc M σ T q v) (hm : heavy M)
    (hs : 0 ≤ s) (ht : t ≤ T) (h : s < t)
    (ho : ∀ u ∈ Ioo s t, sorted (q u))
    (hi : v s = 0 ∨ inward σ (q s) (v s)) :
    inward σ (q t) (v t) ∧ -P σ (q s) (v s) < -P σ (q t) (v t) := by
  have onI := Icc_subset_Icc hs ht
  have hp (u : ℝ) (hu : u ∈ Icc s t) :=
    P_deriv σ (H.speed u (onI hu)) (H.newton u (onI hu))
  have hj (u : ℝ) (hu : u ∈ Icc s t) :=
    J_deriv σ (H.speed u (onI hu)) (H.newton u (onI hu))
  have hk (u : ℝ) (hu : u ∈ Icc s t) :=
    K_deriv σ (H.speed u (onI hu)) (H.newton u (onI hu))
  have signs (u : ℝ) (hu : u ∈ Ioo s t) :
      0 < S σ (q u) ∧ 0 < U M (q u) ∧ 0 < W M (q u) := by
    have hg := factors M (H.free _ (onI (Ioo_subset_Icc_self hu))) (ho u hu).1 (ho u hu).2
    exact ⟨H.positive u ⟨hs.trans hu.1.le,hu.2.trans_le ht⟩,hg.1,hg.2.1⟩
  have a := grow h (fun u hu => (hp u hu).neg) fun u hu => by
    obtain ⟨hS,_,hW⟩ := signs u hu
    rw [neg_mul,neg_neg]
    exact mul_pos (mul_pos M.h₁ hW) hS
  have b := grow h (fun u hu => (hj u hu).neg) fun u hu => by
    obtain ⟨hS,hU,_⟩ := signs u hu
    rw [neg_mul,neg_neg]
    exact mul_pos (mul_pos M.h₂ hU) hS
  have c := grow h (fun u hu => (hj u hu).add (hk u hu)) fun u hu => by
    obtain ⟨hS,hU,hW⟩ := signs u hu
    rw [← add_mul]
    apply mul_pos _ hS
    linarith only [mul_nonneg (sub_nonneg.mpr hm.2) hU.le, mul_pos M.h₃ hW]
  have d := grow h (fun u hu => (hk u hu).add (hp u hu)) fun u hu => by
    obtain ⟨hS,hU,hW⟩ := signs u hu
    rw [← add_mul]
    apply mul_pos _ hS
    linarith only [mul_nonneg (sub_nonneg.mpr hm.1) hW.le, mul_pos M.h₃ hU]
  refine ⟨?_,a⟩
  rcases hi with hi|⟨i,j,k,l⟩
  · simpa [hi,P,J,K,det,rightGap,leftGap,cycle,inward] using And.intro a (And.intro b (And.intro c d))
  exact ⟨i.trans a,j.trans b,k.trans c,l.trans d⟩

/-! ## A first tie is impossible, even at alignment -/

/-- A function positive to the left cannot first vanish with positive slope. -/
lemma boundary {f : ℝ → ℝ} {d : ℝ} (h : s < t) (hp : ∀ u ∈ Ioo s t, 0 < f u)
    (hd : HasDerivAt f d t) (hzero : f t = 0) : d ≤ 0 := by
  apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ioo_mem_nhdsLT h] with u hu
  rw [slope_def_field,hzero,sub_zero]
  exact (div_neg_of_pos_of_neg (hp u hu) (sub_neg.mpr hu.2)).le

/-- At a first tie the left derivative of one gap is nonpositive.
Its Wronskian is strictly positive, even if the endpoint has S = 0. -/
lemma Arc.keep (H : Arc M σ T q v) (hm : heavy M)
    (hs : 0 ≤ s) (ho : sorted (q s)) (hi : v s = 0 ∨ inward σ (q s) (v s)) :
    ∀ t ∈ Icc s T, sorted (q t) := by
  have hw : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs
  let g := fun t => min (A (q t)) (B (q t))
  have cont : ContinuousOn g (Icc s T) := fun t ht =>
    ((A_deriv (H.speed t (hw ht))).continuousAt.min
      (A_deriv (cycle_deriv (H.speed t (hw ht)))).continuousAt).mono_left nhdsWithin_le_nhds
  intro u hu
  by_contra bad
  obtain ⟨t,⟨st,ht⟩,tie,prior⟩ := first_zero cont (lt_min ho.1 ho.2) hu
    (le_of_not_gt (fun h => bad (lt_min_iff.mp h)))
  have before (w : ℝ) (h : w ∈ Ioo s t) : sorted (q w) :=
    lt_min_iff.mp (prior w (Ioo_subset_Ico_self h))
  have mem := hw (show t ∈ Icc s T from ⟨st.le,ht⟩)
  obtain ⟨hp,hj,hjk,hkp⟩ := (H.gain hm hs ht st before hi).1
  have hv := H.speed t mem
  have area_nonneg : 0 ≤ S σ (q t) := ge_of_tendsto
    ((S_deriv σ hv).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT st) fun w h =>
      (H.positive w ⟨hs.trans h.1.le,h.2.trans_le ht⟩).le)
  obtain ⟨hx,hy,hz⟩ := Sundman.lengths (H.free t mem)
  have x : 0 < d12 (q t) := sq_pos_of_pos hx
  have y : 0 < d23 (q t) := sq_pos_of_pos hy
  have z : 0 < d13 (q t) := sq_pos_of_pos hz
  rcases min_choice (A (q t)) (B (q t)) with e|e
  · have he := e.symm.trans tie
    have hd := boundary st (fun w h => (before w h).1) (A_deriv hv) he
    have eq := first σ (q t) (v t)
    rw [he,mul_zero,sub_zero] at eq
    exact (mul_nonpos_of_nonneg_of_nonpos area_nonneg hd).not_gt
      (eq.symm ▸ add_pos (mul_pos (add_pos z x) hp) (mul_pos y hjk))
  have he := e.symm.trans tie
  have hd := boundary (f := fun w => B (q w)) st
    (fun w h => (before w h).2) (A_deriv (cycle_deriv hv)) he
  have eq := second σ (q t) (v t)
  rw [he,mul_zero,sub_zero] at eq
  exact (mul_nonpos_of_nonneg_of_nonpos area_nonneg hd).not_gt
    (eq.symm ▸ add_pos (mul_pos (add_pos x y) hj) (mul_pos z hkp))

/-! ## A finite deadline from the rate of contraction -/

def closing (σ : ℝ) (Q V : Bodies Plane) := -(R σ Q V) / S σ Q

private lemma riccati {f d : ℝ → ℝ} (h : s < T)
    (hf : ∀ u ∈ Icc s T, HasDerivAt f (d u) u)
    (hd : ∀ u ∈ Ioo s T, f u ^ 2 < d u) :
    f s < f T ∧ (0 < f s → T < s + (f s)⁻¹) := by
  have inc {t : ℝ} (ht : t ∈ Ioc s T) : f s < f t :=
    grow ht.1 (fun u hu => hf u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu => (sq_nonneg _).trans_lt (hd u ⟨hu.1,hu.2.trans_le ht.2⟩))
  refine ⟨inc ⟨h,le_rfl⟩,fun hp => ?_⟩
  have pos {t : ℝ} (ht : t ∈ Icc s T) : 0 < f t := by
    rcases ht.1.eq_or_lt with he|he
    · rwa [← he]
    exact hp.trans (inc ⟨he,ht.2⟩)
  have less := grow h (fun u hu =>
    (((hf u hu).inv (pos hu).ne').add (hasDerivAt_id' u)).neg) fun u hu => by
      have hu' := pos (Ioo_subset_Icc_self hu)
      rw [neg_pos,neg_div,neg_add_lt_iff_lt_add,add_zero,lt_div_iff₀ (sq_pos_of_pos hu'),one_mul]
      exact hd u hu
  change -((f s)⁻¹ + s) < -((f T)⁻¹ + T) at less
  linarith only [less, inv_pos.mpr (pos (right_mem_Icc.mpr h.le))]

/-- The closing rate −R/S satisfies x' > x². Once x > 0 the time
remaining in a nondegenerate triangle is less than 1/x. -/
lemma Arc.time (H : Arc M σ T q v) (hm : heavy M)
    (hs : 0 ≤ s) (h : s < T) (hT : 0 < S σ (q T))
    (hi : v s = 0 ∨ inward σ (q s) (v s))
    (ho : ∀ t ∈ Ioo s T, sorted (q t)) :
    closing σ (q s) (v s) < closing σ (q T) (v T) ∧
    (0 < closing σ (q s) (v s) → T < s + (closing σ (q s) (v s))⁻¹) := by
  have onI : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs
  have pos (u : ℝ) (hu : u ∈ Icc s T) : 0 < S σ (q u) := by
    rcases hu.2.eq_or_lt with he|he
    · rwa [he]
    exact H.positive u ⟨hs.trans hu.1,he⟩
  have hd (u : ℝ) (hu : u ∈ Icc s T) :=
    ((R_deriv σ (H.speed u (onI hu)) (H.newton u (onI hu))).neg.div
      (S_deriv σ (H.speed u (onI hu))) (pos u hu).ne')
  refine riccati h hd ?_
  intro u hu
  have hw := Ioo_subset_Icc_self hu
  obtain ⟨hp,_,_,hk⟩ := (H.gain hm hs hu.2.le hu.1
    (fun w h => ho w ⟨h.1,h.2.trans hu.2⟩) hi).1
  have hc := (factors M (H.free u (onI hw)) (ho u hu).1 (ho u hu).2).2.2
  have hr := neg_pos.mp hp
  have hprod := mul_neg_of_neg_of_pos hr (show 0 < K σ (q u) (v u) by linarith)
  simp only [Pi.div_apply,Pi.neg_apply]
  rw [div_pow,div_lt_div_iff_of_pos_right (sq_pos_of_pos (pos u hw)),neg_sq]
  linarith only [cross σ (q u) (v u),hprod,mul_pos hc (sq_pos_of_pos (pos u hw))]

end ThreeBody.Release.Planar
