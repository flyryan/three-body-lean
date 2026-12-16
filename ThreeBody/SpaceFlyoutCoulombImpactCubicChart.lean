module

public import ThreeBody.SpaceFlyoutCoulombImpactAllGerm
public import ThreeBody.SpatialSignalMotion
public import ThreeBody.SpaceMeterCubic

/-! # A common analytic clock with denominator three -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
/-- A clock that gains at least the cube of a right increment has a
regular or a cubic zero. We require only a one-sided, local lower bound. -/
lemma clock_order {x : ℝ} (hφ : AnalyticAt ℝ φ x)
    (hi : StrictMono φ) (ha : 0 < a)
    (hl : ∀ᶠ t in 𝓝[>] x, a*(t-x)^3 ≤ φ t - φ x) :
    ∃ (n : ℕ) (h : ℝ → ℝ), (n=1 ∨ n=3) ∧ AnalyticAt ℝ h x ∧ h x = 0 ∧
      deriv h x ≠ 0 ∧ ∀ᶠ t in 𝓝 x, φ t - φ x = h t^n := by
  have hr : ∀ᶠ t in 𝓝[>] x, φ x < φ t := by
    filter_upwards [self_mem_nhdsWithin] with t ht using hi ht
  obtain ⟨n,g,hn,hg,hp,he⟩ := Signal.vanishing_order hφ hr
  have h₀ : n ≤ 3 := by
    by_contra! h
    have hk := (((tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 x) (𝓝 x)).sub_const x).pow (n-3)).mul hg.continuousAt.tendsto
    simp only [sub_self,zero_pow (show n-3≠0 by omega),zero_mul] at hk
    obtain ⟨t,ht,ht',he',ht''⟩ := ((eventually_mem_nhdsWithin (a:=x) (s:=Ioi x)).and
      (hl.and ((he.and (hk.eventually (gt_mem_nhds ha))).filter_mono nhdsWithin_le_nhds))).exists
    change (t-x)^(n-3)*g t < a at ht''
    have hn' : (t-x)^n=(t-x)^3*(t-x)^(n-3) := by
      rw [←pow_add,show 3+(n-3)=n by omega]
    rw [he',hn',mul_assoc,mul_comm a] at ht'
    exact ht''.not_ge (le_of_mul_le_mul_left ht' (pow_pos (sub_pos.mpr (show x<t from ht)) _))
  have h₂ : n ≠ 2 := by
    rintro rfl
    obtain ⟨t,ht,he',hp'⟩ := ((eventually_mem_nhdsWithin (a:=x) (s:=Iio x)).and
      ((he.and (hg.continuousAt.eventually (lt_mem_nhds hp))).filter_mono nhdsWithin_le_nhds)).exists
    exact (sub_neg.mpr (hi (show t<x from ht))).not_ge
      (he'.symm ▸ mul_nonneg (sq_nonneg _) hp'.le)
  obtain ⟨w,hw,h₃,hw'⟩ := Signal.root_at hg hp hn
  refine ⟨n,fun t => (t-x)*w t,by omega,(analyticAt_id.sub analyticAt_const).mul hw,
    by simp,?_,?_⟩
  · have hd := ((hasDerivAt_id' x).sub_const x).fun_mul hw.hasStrictDerivAt.hasDerivAt
    rw [hd.deriv]
    simpa using h₃.ne'
  filter_upwards [he,hw'] with t ht ht'
  rw [mul_pow,ht',ht]

/-- The physical variable is the cube of a signed local parameter, including
the ordinary case. -/
def chart (p : ℝ → ℝ) (τ u : ℝ) := p (τ + u^3)

lemma clock_chart {x : ℝ} (hφ : AnalyticAt ℝ φ x)
    (hi : StrictMono φ) (ha : 0 < a)
    (hl : ∀ᶠ t in 𝓝[>] x, a*(t-x)^3 ≤ φ t - φ x)
    (hf : AnalyticAt ℝ (fun t => p (φ t)) x) :
    AnalyticAt ℝ (chart p (φ x)) 0 := by
  obtain ⟨n,h,hn,hh,hx,hd,he⟩ := clock_order hφ hi ha hl
  obtain ⟨k,hk,hk₀,hk₁⟩ := Signal.inverse_at hh hd
  rw [hx] at hk hk₀ hk₁
  have h' : AnalyticAt ℝ (fun u : ℝ => p (φ x+u^n)) 0 := by
    rw [←hk₀] at hf
    apply (hf.comp hk).congr
    filter_upwards [hk₁,hk.continuousAt.eventually (hk₀.symm ▸ he : ∀ᶠ t in 𝓝 (k 0),
      φ t - φ x = h t ^ n)] with t ht h₁
    simp only [Function.comp_apply]
    rw [ht] at h₁
    rw [←h₁,add_sub_cancel]
  rcases hn with rfl | rfl
  · simp only [pow_one] at h'
    have ha' : AnalyticAt ℝ (fun u : ℝ => u^3) 0 := analyticAt_id.pow _
    have h₁ : AnalyticAt ℝ (fun u : ℝ => p (φ x+u)) ((0:ℝ)^3) := by simpa using h'
    exact h₁.comp (f:=fun u : ℝ => u^3) ha'
  exact h'

end Impact

end Tidal.LongRange

end ThreeBody.Space
