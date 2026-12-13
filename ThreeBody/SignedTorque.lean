module

public import ThreeBody.FlatForce

/-! # A lower bound for angular impulse when reversal is confined to a short final interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Binary
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r u h d a b c k p l : ℝ} {q v : ℝ → Bodies E} {M : Masses} {Q V : Bodies E}

lemma constant_sign {F : ℝ → ℝ} (hu : 0 ≤ u) (hc : ContinuousOn F (Icc 0 u))
    (hn : ∀ s ∈ Icc 0 u, F s ≠ 0) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ s ∈ Icc 0 u, σ * F s = |F s| := by
  have h₀ := left_mem_Icc.mpr hu
  rcases lt_or_gt_of_ne (hn 0 h₀) with h|h
  · refine ⟨-1,by simp,?_⟩
    intro s hs
    have hh : F s < 0 := by
      by_contra! hb
      obtain ⟨t,ht,he⟩ := isPreconnected_Icc.intermediate_value h₀ hs hc
        (show (0:ℝ) ∈ Icc (F 0) (F s) from ⟨h.le,hb⟩)
      exact hn _ ht he
    rw [abs_of_neg hh,neg_one_mul]
  refine ⟨1,abs_one,?_⟩
  intro s hs
  have hh : 0 < F s := by
    by_contra! hb
    obtain ⟨t,ht,he⟩ := isPreconnected_Icc.intermediate_value hs h₀ hc
      (show (0:ℝ) ∈ Icc (F s) (F 0) from ⟨hb,h.le⟩)
    exact hn _ ht he
  rw [abs_of_pos hh,one_mul]

lemma increase_on {f g : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (g s) s)
    (hp : ∀ s ∈ Ioo a b, l ≤ g s) :
    l*(b-a) ≤ f b-f a := by
  have hm : MonotoneOn (fun s => f s-l*s) (Icc a b) := by
    have hh (s : ℝ) (hs : s ∈ Ioo a b) :
        HasDerivAt (fun t => f t-l*t) (g s-l) s := by
      simpa using! (hd s hs).sub ((hasDerivAt_id' s).const_mul l)
    exact mono_closed (hc.sub (continuousOn_const.mul continuousOn_id)) hh
      (fun _ hs => sub_nonneg.mpr (hp _ hs))
  have h := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  linarith only [h]

/-- A decreasing positive area factor enhances the initial sign of the torque. -/
theorem imbalance {J F A : ℝ → ℝ} (ha : 0 < a) (hu : a ≤ u) (ht : u < T)
    (h₀ : J 0 = 0) (hc : ContinuousOn J (Ico 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt J (F s * A s) s)
    (hA : AntitoneOn A (Ico 0 T)) (hp : ∀ s ∈ Ico 0 T, 0 < A s)
    (hf : ContinuousOn F (Icc 0 u)) (hn : ∀ s ∈ Icc 0 u, F s ≠ 0)
    (hi : ∀ s ∈ Icc 0 a, l ≤ |F s|)
    (hk : 0 < k) (hb : ∀ s ∈ Ioo u T, |F s| ≤ k) (he : k*(T-u) < l*a) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ico u T, d ≤ |J t| := by
  have hu₀ := ha.trans_le hu
  obtain ⟨σ,hσ,hw⟩ := constant_sign hu₀.le hf hn
  have keep {x y L : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < T)
      (hg : ∀ s ∈ Ioo x y, L ≤ (σ*F s)*A s) :
      L*(y-x) ≤ σ*J y-σ*J x := by
    apply increase_on (g := fun s => (σ*F s)*A s) hxy
      (continuousOn_const.mul (hc.mono (fun _ h => ⟨hx.trans h.1,h.2.trans_lt hy⟩))) _ hg
    intro s hs
    rw [mul_assoc]
    exact (hd _ ⟨hx.trans_lt hs.1,hs.2.trans hy⟩).const_mul σ
  have hU : u ∈ Ico 0 T := ⟨hu₀.le,ht⟩
  have h₁ : l*A u*(a-0) ≤ σ*J a-σ*J 0 := by
    apply keep le_rfl ha.le (hu.trans_lt ht)
    intro s hs
    have hs' : s ∈ Icc 0 u := ⟨hs.1.le,hs.2.le.trans hu⟩
    rw [hw s hs']
    exact mul_le_mul (hi s (Ioo_subset_Icc_self hs)) (hA ⟨hs'.1,hs'.2.trans_lt ht⟩ hU hs'.2)
      (hp _ hU).le (abs_nonneg _)
  have h₂ : 0*(u-a) ≤ σ*J u-σ*J a := by
    apply keep ha.le hu ht
    intro s hs
    have hs' : s ∈ Icc 0 u := ⟨ha.le.trans hs.1.le,hs.2.le⟩
    rw [hw s hs']
    exact mul_nonneg (abs_nonneg _) (hp s ⟨hs'.1,hs.2.trans ht⟩).le
  refine ⟨(l*a-k*(T-u))*A u,mul_pos (sub_pos.mpr he) (hp _ hU),?_⟩
  intro s hs
  have h₃ : -k*A u*(s-u) ≤ σ*J s-σ*J u := by
    apply keep hu₀.le hs.1 hs.2
    intro b hb'
    have h₀' := hb b ⟨hb'.1,hb'.2.trans hs.2⟩
    have h₄ := hA hU ⟨hu₀.le.trans hb'.1.le,hb'.2.trans hs.2⟩ hb'.1.le
    have h₅ : -k ≤ σ*F b := (abs_le.mp (by rwa [abs_mul,hσ,one_mul])).1
    exact (mul_le_mul_of_nonpos_left h₄ (neg_nonpos.mpr hk.le)).trans
      (mul_le_mul_of_nonneg_right h₅ (hp b ⟨hu₀.le.trans hb'.1.le,hb'.2.trans hs.2⟩).le)
  have h₄ := le_abs_self (σ*J s)
  rw [abs_mul,hσ,one_mul] at h₄
  rw [h₀] at h₁
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left hs.2.le (mul_pos hk (hp _ hU)).le]

end ThreeBody.Release.Binary
