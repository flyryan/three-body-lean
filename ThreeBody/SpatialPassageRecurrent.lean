module

public import ThreeBody.SpatialPassageWindow
public import ThreeBody.SpaceFlyoutClassical

/-! # Repeated exact crossings on the physical solution -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
/-- The endpoints for all three speeds can be witnessed at the same
two times. The intermediate values need not occur simultaneously. -/
def Sweep (f : ℝ → Triple3) (l h t T : ℝ) :=
  (∃ s ∈ Icc t (t+T), ∀ i, rate f i s < l) ∧
  (∃ u ∈ Icc t (t+T), ∀ i, h < rate f i u) ∧
  ∀ i, Icc l h ⊆ rate f i '' Icc t (t+T)

theorem speed_continuous (hf : Flyout.Classical M Q V univ f) (i : Side) :
    Continuous (rate f i) := by
  have he : rate f i = fun t => ‖vector i (deriv f t)‖ :=
    funext fun t => congrArg norm (derivative i (hf.2.2 t (mem_univ _)).1).deriv
  rw [he]
  exact continuous_iff_continuousAt.mpr fun t =>
    (derivative i (hf.2.2 t (mem_univ _)).2).continuousAt.norm

lemma values (hf : Flyout.Classical M Q V univ f)
    (hu : ∃ s ∈ Icc t (t+T), ∀ i, rate f i s < l)
    (hv : ∃ s ∈ Icc t (t+T), ∀ i, h < rate f i s) :
    Sweep f l h t T := by
  refine ⟨hu,hv,fun i => ?_⟩
  obtain ⟨u,hs,hs'⟩ := hu
  obtain ⟨v,ht,ht'⟩ := hv
  exact (Icc_subset_Icc (hs' i).le (ht' i).le).trans (Icc_subset_uIcc.trans
    ((intermediate_value_uIcc (speed_continuous hf i).continuousOn).trans
      (image_mono (ordConnected_Icc.uIcc_subset hs ht))))

theorem recurrent {X Y : ℝ → E} (g : Comparison M f X Y W T)
    (hf : Flyout.Classical M Q V univ f)
    (he : ∀ᶠ t in atTop, M.energyOf (f t) (deriv f t) ≤ e)
    (hu : Envelope M f a b) (hs : Bands M e a b c l h) :
    ∀ᶠ t in atTop, Sweep f l h t T := by
  obtain ⟨⟨u,h₁,h₂,h₃⟩,v,h₄,h₅,h₆⟩ := endpoints g he hu hs
  have hz : ∀ i, model M W (Y u) i < l := by
    intro i;cases i
    · exact h₁
    · exact h₂
    exact h₃
  have hw : ∀ i, h < model M W (Y v) i := by
    intro i;cases i
    · exact h₄
    · exact h₅
    exact h₆
  exact ((less g hz).and (greater g hw)).mono fun _ ht => values hf ht.1 ht.2

theorem fails (hl : l < h) (hr : ∀ᶠ t in atTop, Sweep f l h t T) (i : Side) :
    ¬ speedLimit f i := by
  rintro ⟨v,hv⟩
  rcases lt_or_ge v h with hp|hp
  · obtain ⟨S,hS⟩ := eventually_atTop.mp (hv.eventually (gt_mem_nhds hp))
    obtain ⟨t,ht,_,⟨s,hs,hs'⟩,_⟩ := ((eventually_ge_atTop S).and hr).exists
    exact (hs' i).not_ge (hS s (ht.trans hs.1)).le
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hv.eventually (lt_mem_nhds (hl.trans_le hp)))
  obtain ⟨t,ht,⟨s,hs,hs'⟩,_⟩ := ((eventually_ge_atTop S).and hr).exists
  exact (hs' i).not_ge (hS s (ht.trans hs.1)).le

end Tidal.Passage

end ThreeBody.Space
