module

public import ThreeBody.SpaceFlyoutCoulombPulse

/-! # Joint limit points of two bounded size records -/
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
def Site (p q : ℝ → ℝ) (x y : ℝ) :=
  ∃ w : ℕ → ℝ, Tendsto w atTop atTop ∧
    Tendsto (fun n => p (w n)) atTop (𝓝 x) ∧
    Tendsto (fun n => q (w n)) atTop (𝓝 y)

lemma Site.swap (h : Site p q x₁ x₂) : Site q p x₂ x₁ := by
  obtain ⟨w,hw,h₁,h₂⟩ := h
  exact ⟨w,hw,h₂,h₁⟩

lemma Site.positive (h : Site p q x₁ x₂) (j : Pulse b k p) : 0 ≤ x₁ := by
  obtain ⟨w,hw,h₁,_⟩ := h
  exact ge_of_tendsto h₁ (hw.eventually j.nonneg)

lemma extract (hp : Finite p) (hq : Finite q) (hw : Tendsto w₀ atTop atTop) :
    ∃ x y : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => p (w₀ (φ n))) atTop (𝓝 x) ∧
      Tendsto (fun n => q (w₀ (φ n))) atTop (𝓝 y) := by
  obtain ⟨b,_,hb⟩ := hp
  obtain ⟨c,_,hc⟩ := hq
  have h : ∀ᶠ n in atTop, (p (w₀ n),q (w₀ n)) ∈ Icc (-b,-c) (b,c) := by
    filter_upwards [hw.eventually hb,hw.eventually hc] with n ht hu
    exact ⟨⟨(abs_le.mp ht).1,(abs_le.mp hu).1⟩,⟨(abs_le.mp ht).2,(abs_le.mp hu).2⟩⟩
  obtain ⟨a,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq'
    (x:=fun n => (p (w₀ n),q (w₀ n))) h.frequently
  exact ⟨a.1,a.2,φ,hφ,ht.fst_nhds,ht.snd_nhds⟩

lemma of_sites (hp : Finite p) (hq : Finite q)
    {P : ℝ → ℝ → Prop}
    (hs : ∀ x y, Site p q x y → ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), P z.1 z.2) :
    ∀ᶠ t in atTop, P (p t) (q t) := by
  by_contra hh
  have hn : ∃ᶠ t in atTop, ¬ P (p t) (q t) := not_eventually.mp hh
  choose w hw hne using fun n : ℕ => frequently_atTop.mp hn n
  have hu : Tendsto w atTop atTop :=
    tendsto_atTop_mono (fun n => hw n) tendsto_natCast_atTop_atTop
  obtain ⟨x,y,φ,hφ,h₁,h₂⟩ := extract hp hq hu
  have hc : Site p q x y := ⟨w ∘ φ,hu.comp hφ.tendsto_atTop,h₁,h₂⟩
  obtain ⟨n,hn⟩ := ((h₁.prodMk_nhds h₂).eventually (hs x y hc)).exists
  exact hne (φ n) hn

lemma limit_of_sites (hp : Finite p) (hq : Finite q) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hs : ∀ x y, Site p q x y → g (x,y) = a) :
    Tendsto (fun t => g (p t,q t)) atTop (𝓝 a) := by
  apply tendsto_def.mpr
  intro U hU
  refine of_sites hp hq (P:=fun x y => g (x,y) ∈ U) ?_
  intro x y hxy
  rw [←hs x y hxy] at hU
  exact hg.continuousAt.tendsto.eventually hU

lemma Site.window (j : Pulse b k p) (hx : Tendsto (fun n => p (w₀ n)) atTop (𝓝 x₁))
    (hw : Tendsto w₀ atTop atTop) (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (w₀ n) (w₀ n+δ), |p t-x₁| < ε := by
  obtain ⟨B,hB,hh⟩ := j.tame
  refine ⟨(ε/2)/B,by positivity,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hx _ (_root_.half_pos hε),
    hw.eventually hh] with n hn ht
  intro t hu
  rw [Real.dist_eq] at hn
  have hi := (ht t hu.1).trans
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hu.2) hB.le)
  rw [mul_div_cancel₀ _ hB.ne'] at hi
  exact (abs_sub_le _ (p (w₀ n)) _).trans_lt (by linarith only [hi,hn])

end Echo

end Tidal.LongRange

end ThreeBody.Space
