module

public import SideOrder.Force

/-! # Four increasing combinations of the side momenta -/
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

end ThreeBody.Release.Planar
