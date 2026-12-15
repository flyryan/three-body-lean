module

public import ThreeBody.SpaceFlyoutCoulombWindowError

/-! # A scalar limit equation allowing singular isolated minima -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
def curve (b k x : ℝ) := b+k/√x

/-- The inner squared size has a smooth velocity at an isolated collision.
Only off the contacts is its curvature prescribed. -/
structure Pulse (b k : ℝ) (p : ℝ → ℝ) : Prop where
  pos : 0 < k
  nonneg : ∀ᶠ t in atTop, 0 ≤ p t
  bounded : Finite p
  smooth : ∀ᶠ t in atTop, DifferentiableAt ℝ p t ∧ ContinuousAt (deriv p) t
  law : ∃ (good : ℝ → Prop) (err : ℝ → ℝ), (∀ T, Sundman.Pieces T good) ∧
    Tendsto err atTop (𝓝 0) ∧ ∀ᶠ t in atTop, good t → 0 < p t ∧
      HasDerivAt (deriv p) (curve b k (p t) + err t) t

namespace Pulse
variable (j : Pulse b k p)
include j

lemma lower (ha : a < c) : ∀ᶠ s in atTop, ∀ t ≥ s,
    (∀ u ∈ Icc s t, 0 < p u → c ≤ curve b k (p u)) → Bent p (deriv p) a s t := by
  obtain ⟨good,err,hg,hl,hd⟩ := j.law
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (j.smooth.and (hd.and (hl.eventually (lt_mem_nhds (sub_neg.mpr ha)))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (0:ℝ)] with s hs hp
  intro t _ hm
  refine ⟨fun _ h => (hT _ (hs.trans h.1)).1.1.hasDerivAt,?_⟩
  intro i v hi hiv hv
  have hx : deriv p i-a*i ≤ deriv p v-a*v := by
    apply (hg t).compare (f:=fun x => deriv p x-a*x) (hp.trans hi) hv hiv
    · intro u hu
      exact ((hT _ (hs.trans (hi.trans hu.1))).1.2.sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    intro u hu hh
    have hvu := hi.trans hu.1.le
    obtain ⟨_,hi',ha'⟩ := hT u (hs.trans hvu)
    obtain ⟨hx,hy⟩ := hi' hh
    refine ⟨_,?_,hy.sub ((hasDerivAt_id' u).const_mul a)⟩
    linarith only [ha',hm u ⟨hvu,hu.2.le.trans hv⟩ hx]
  linarith only [hx]

lemma upper (ha : c < a) : ∀ᶠ s in atTop, ∀ t ≥ s,
    (∀ u ∈ Icc s t, 0 < p u → curve b k (p u) ≤ c) →
      Bent (fun u => -p u) (fun u => -deriv p u) (-a) s t := by
  obtain ⟨good,err,hg,hl,hd⟩ := j.law
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (j.smooth.and (hd.and (hl.eventually (gt_mem_nhds (sub_pos.mpr ha)))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (0:ℝ)] with s hs hp
  intro t _ hm
  refine ⟨fun _ h => (hT _ (hs.trans h.1)).1.1.hasDerivAt.neg,?_⟩
  intro i v hi hiv hv
  have hx : a*i-deriv p i ≤ a*v-deriv p v := by
    apply (hg t).compare (f:=fun x => a*x-deriv p x) (hp.trans hi) hv hiv
    · intro u hu
      exact ((continuousAt_const.mul continuousAt_id).sub
        (hT _ (hs.trans (hi.trans hu.1))).1.2).continuousWithinAt
    intro u hu hh
    have hvu := hi.trans hu.1.le
    obtain ⟨_,hi',ha'⟩ := hT u (hs.trans hvu)
    obtain ⟨hx,hy⟩ := hi' hh
    refine ⟨_,?_,((hasDerivAt_id' u).const_mul a).sub hy⟩
    linarith only [ha',hm u ⟨hvu,hu.2.le.trans hv⟩ hx]
  linarith only [hx]

lemma tame : ∃ B > 0, ∀ᶠ t in atTop, ∀ s ≥ t, |p s-p t| ≤ B*(s-t) := by
  obtain ⟨c,_,hc⟩ := j.bounded
  have ha : Lower p (deriv p) (b-1) := by
    filter_upwards [j.lower (sub_one_lt b)] with s hs
    intro t ht
    exact hs _ ht (fun u _ _ => le_add_of_nonneg_right (div_nonneg j.pos.le (Real.sqrt_nonneg _)))
  let A := 2*c/1-(b-1)*1/2
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),lip (q:=deriv p) ?_⟩
  filter_upwards [speed_cap hc ha one_pos,j.smooth] with t ht hh
  exact ⟨hh.1.hasDerivAt,le_max_of_le_right ht⟩

end Pulse

end Echo

end Tidal.LongRange

end ThreeBody.Space
