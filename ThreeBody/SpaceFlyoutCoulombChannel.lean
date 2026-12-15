module

public import ThreeBody.SpaceFlyoutCoulombVerdict

/-! # A linearly receding body without any assumption on the other distance -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open RadialPhase (instant outside)
open Flyout (innerMass outerMass inner_pos outer_pos left right left_pos right_pos)
open Detection (gravity positive_gravity dilation radial effect)
open Ejection (Ejected)
variable {h u : ℝ}

structure Channel (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) where
  H : Flight M e D f
  c : ℝ
  T : ℝ
  W : E
  hc : 0 < c
  hT : 0 < T
  future : Ici T ⊆ D
  sep : ∀ t ≥ T, c*t ≤ separation (f t)
  velocity : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)
  error : ∀ t ≥ T, ‖W - deriv (jacobi M f) t‖ ≤ Detection.gravity M / c^2 / t

theorem channel (H : Flight M e D f) (h : Ejected D f) : Nonempty (Channel M e D f) := by
  obtain ⟨T,c,hc,hd,hs⟩ := h
  have hp : 0 < max T 1 := zero_lt_one.trans_le (le_max_right _ _)
  have he (t : ℝ) (ht : max T 1 ≤ t) := hs t ((le_max_left _ _).trans ht)
  have hf : Ici (max T 1) ⊆ D := (Ici_subset_Ici.mpr (le_max_left _ _)).trans hd
  obtain ⟨W,hW,hw⟩ := BoundedPair.power_tail (m:=deriv (jacobi M f)) (n:=1)
    (T:=max T 1) (p:=fun t => t) (q:=fun _ => (1:ℝ)) (by decide)
    (div_pos (positive_gravity M) (sq_pos_of_pos hc)) zero_lt_one
    (fun _ ht => hp.trans_le ht) tendsto_id (fun _ _ => le_rfl) (fun t _ => hasDerivAt_id' t)
    (by
      intro t ht
      have ht' := mul_pos hc (hp.trans_le ht)
      exact ⟨_,Ejection.spectator_law H (hf ht) (ht'.trans_le (he t ht)),
        by simpa only [Nat.reduceAdd,mul_pow,div_div]
          using BoundedPair.pull_bound (M:=M) ht' (he t ht)⟩)
  exact ⟨⟨H,c,_,W,hc,hp,hf,he,hW,by simpa using hw⟩⟩

namespace Channel
variable (j : Channel M e D f)

include j in
lemma escapes : Ejected D f := ⟨j.T,j.c,j.hc,j.future,j.sep⟩
lemma late : ∀ᶠ t in atTop, j.T ≤ t := eventually_ge_atTop j.T
lemma pos (ht : j.T ≤ t) : 0 < t := j.hT.trans_le ht
lemma apart (ht : j.T ≤ t) : 0 < separation (f t) :=
  (mul_pos j.hc (j.pos ht)).trans_le (j.sep t ht)
lemma law (ht : j.T ≤ t) : Physical M e f t := j.H.laws _ (j.future ht)
lemma ordinary (ht : j.T ≤ t) (hr : 0 < lengthAt f t) : Sundman.ordinary (f t) :=
  Ejection.outside_regular (j.apart ht) hr
lemma continuous (ht : j.T ≤ t) : ContinuousAt (lengthAt f) t :=
  (pair_cont.continuousAt.comp (j.law ht).cont).norm

def limit := (e - outerMass M * (‖j.W‖^2/2))/innerMass M

end Channel

end Tidal.LongRange

end ThreeBody.Space
