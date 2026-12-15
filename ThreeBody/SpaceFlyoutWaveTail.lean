module

public import ThreeBody.SpaceFlyoutWaveIntegral

/-! # A launch bound from a finite approximate invariant -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
/-- P is the correction divided by the local scale. D is its derivative with
that scale put back. The order need not be unbounded for the estimate. -/
structure Corrector (P D : State → ℂ) (p c : ℝ) (N : ℕ) : Prop where
  order : 0 < N
  nonneg : 0 ≤ c
  small : ∃ K : ℝ, ∀ {a b}, Region a p b → ‖P a‖ ≤ K*b
  action : ∀ {W s l b}, Dynamics W s l → Region (W s) p b →
    HasDerivAt (fun u => P (W u)) (D (W s)/(l:ℂ)) s
  remainder : ∀ {a b}, Region a p b →
    ‖(a.torque:ℂ) + a.χ * P a + D a‖ ≤ c*b^(N+1)

namespace Corrector
variable {P₀ D₀ : State → ℂ} {N : ℕ} {W : ℝ → State} {l j : ℝ → ℝ}
  (C : Corrector P₀ D₀ p c N)
include C

lemma limit (h : Track p k W l j) :
    Tendsto (fun t => j t+l t*(P₀ (W t)).re) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := C.small
  have ht : Tendsto (fun t => l t*(P₀ (W t)).re) atTop (𝓝 0) := by
    have hi : Tendsto (fun t => (100001/100000:ℝ)*(K*decay p t)) atTop (𝓝 0) := by
      simpa using ((decay_limit h.speed).const_mul K).const_mul (100001/100000:ℝ)
    apply squeeze_zero_norm' _ hi
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (h.dynamics t ht).pos]
    exact mul_le_mul (h.scale_le t ht) ((Complex.abs_re_le_norm _).trans
      (hK (h.region t ht))) (abs_nonneg _) (by norm_num)
  simpa only [add_zero] using h.final.add ht

lemma drift (h : Track p k W l j) (hs : 0 ≤ s) :
    ∃ d, HasDerivAt (fun t => j t+l t*(P₀ (W t)).re) d s ∧
         |d| ≤ c*decay p s^(N+1) := by
  have hd := C.action (h.dynamics s hs) (h.region s hs)
  have hv := (h.torque s hs).add ((h.scale s hs).mul (real_rate hd))
  refine ⟨_,hv,?_⟩
  have hu := (Complex.abs_re_le_norm _).trans (C.remainder (h.region s hs))
  rw [Complex.add_re,Complex.add_re,Orbit.real_mul_re,Complex.ofReal_re,add_assoc] at hu
  simp only [Complex.div_ofReal_re,mul_div_cancel₀ _ (h.dynamics s hs).pos.ne']
  exact hu

theorem launch (H : Slow.selects p k) :
    |k + (frequency k)⁻¹ * (P₀ (origin p k)).re| ≤ budget N p c := by
  obtain ⟨W,l,j,h⟩ := reduction H
  have he := total C.order h.speed C.nonneg (C.limit h) (fun _ hu => C.drift h hu)
  simpa only [h.start,h.start_scale,h.start_spin] using he

end Corrector

end Tidal.Shooting.Wave

end ThreeBody.Space
