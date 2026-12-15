module

public import ThreeBody.SpaceFlyoutShiftRegion

/-! # A tail remainder for the true limiting angular momentum -/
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
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
structure Transient (p k : ℝ) (W : ℝ → Wave.State) (l j : ℝ → ℝ) : Prop where
  speed : 1 ≤ p
  start : W 0 = origin p k
  start_scale : l 0 = (frequency k)⁻¹
  start_spin : j 0 = k
  final : Tendsto j atTop (𝓝 (target p k))
  scale_le : ∀ s ≥ 0, l s ≤ 100001/100000
  region : ∀ s ≥ 0, Region (W s) p (decay p s)
  dynamics : ∀ s ≥ 0, Wave.Dynamics W s (l s)
  scale : ∀ s ≥ 0, HasDerivAt l (W s).χ s
  torque : ∀ s ≥ 0, HasDerivAt j (W s).torque s

theorem reduction (H : Arc p k D f) : ∃ W l j, Transient p k W l j := by
  obtain ⟨o,ho⟩ := H.path
  obtain ⟨q,hq,hl⟩ := ho.lift
  have ready (s : ℝ) (hs : 0 ≤ s) : o.Ready q k s :=
    ⟨hl s hs,ho.h_neg hs,ho.balance s hs⟩
  refine ⟨o.code q k,o.scale,o.j,ho.speed,ho.code_initial hq,ho.initial_scale,ho.j_initial,
    ho.final,fun s hs => (Local.scale_limits (ready s hs) ho hs).2,
    fun s hs => Local.envelope (ready s hs) ho hs,?_,fun s hs => (ready s hs).flow_scale,
    fun s hs => (ready s hs).flow_j⟩
  intro s hs
  have L := ready s hs
  exact ⟨L.pos,L.flow_u,L.flow_v,L.flow_Z,L.flow_S,L.flow_K⟩

namespace Remainder
variable {P₀ D₀ : Wave.State → ℂ} {N : ℕ} {W : ℝ → Wave.State} {l j : ℝ → ℝ}
  (C : Corrector P₀ D₀ p c N)
include C

lemma limit (h : Transient p k W l j) :
    Tendsto (fun t => j t+l t*(P₀ (W t)).re) atTop (𝓝 (target p k)) := by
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

lemma drift (h : Transient p k W l j) (hs : 0 ≤ s) :
    ∃ d, HasDerivAt (fun t => j t+l t*(P₀ (W t)).re) d s ∧
         |d| ≤ c*decay p s^(N+1) := by
  have hd := C.action (h.dynamics s hs) (h.region s hs)
  have hv := (h.torque s hs).add ((h.scale s hs).mul (real_rate hd))
  refine ⟨_,hv,?_⟩
  have hu := (Complex.abs_re_le_norm _).trans (C.remainder (h.region s hs))
  rw [Complex.add_re,Complex.add_re,Orbit.real_mul_re,Complex.ofReal_re,add_assoc] at hu
  simp only [Complex.div_ofReal_re,mul_div_cancel₀ _ (h.dynamics s hs).pos.ne']
  exact hu

lemma tail (h : Transient p k W l j) (hs : 0 ≤ s) :
    |j s+l s*(P₀ (W s)).re-target p k| ≤ budget N p c * decay p s ^ N := by
  have hz := limit C h
  let G := fun t => j t+l t*(P₀ (W t)).re
  have ha : ‖target p k - G s‖ ≤ budget N p c * decay p s ^ N := by
    apply le_of_tendsto (hz.sub_const (G s)).norm
    filter_upwards [eventually_ge_atTop s] with t ht
    have hf : ‖G t - G s‖ ≤ budget N p c * decay p s^N - budget N p c * decay p t^N := by
      apply displacement (m:=G) (g₀:=fun z => budget N p c * decay p z^N) ht
      intro u hu
      have hu' := hs.trans hu.1
      obtain ⟨d,hd,he⟩ := drift C h hu'
      exact ⟨_,_,hd,Wave.primitive C.order h.speed hu',by rw [neg_neg,Real.norm_eq_abs]; exact he⟩
    have hb : 0 ≤ budget N p c := by have := h.speed; have := C.nonneg; unfold budget; positivity
    exact hf.trans (sub_le_self _ (mul_nonneg hb (pow_nonneg (decay_pos h.speed (hs.trans ht)).le _)))
  rw [norm_sub_rev,Real.norm_eq_abs] at ha
  exact ha

theorem launch (g : Arc p k D f) :
    |k + (frequency k)⁻¹ * (P₀ (origin p k)).re - target p k| ≤ budget N p c := by
  obtain ⟨W,l,j,hg⟩ := reduction g
  have hh := tail C hg (s:=0) le_rfl
  simpa only [hg.start,hg.start_scale,hg.start_spin,show decay p 0 = 1 by norm_num [decay],
    one_pow,mul_one] using hh

end Remainder

end Tidal.Shooting.Shift

end ThreeBody.Space
