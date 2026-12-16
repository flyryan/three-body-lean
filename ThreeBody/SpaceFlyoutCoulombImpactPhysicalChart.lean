module

public import ThreeBody.SpaceFlyoutCoulombImpactCubicChart

/-! # Analyticity of the physical inertia in the signed cube root of time -/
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
lemma analytic_globe (j : Run M e z) (s : ℝ) : AnalyticAt ℝ (globe M e z) s := by
  have ha : AnalyticAt ℝ (compressed (width M e)) s := by
    have hb : AnalyticAt ℝ (fun u : ℝ => 2*u/width M e) s :=
      (analyticAt_const.mul analyticAt_id).div_const
    have hc := analyticAt_rexp.comp hb
    exact (hc.sub analyticAt_const).div (hc.add analyticAt_const) (by
      exact (add_pos (Real.exp_pos _) one_pos).ne')
  have hb := Signal.analytic_series j.series (compressed_inside (width M e) s)
  apply (hb.comp ha).congr
  filter_upwards with u
  simp only [Function.comp_apply,diskPath,expanded_compressed (width_pos M e)]

lemma globe_chart (j : Run M e z) (s : ℝ) (x y : E) :
    AnalyticAt ℝ (chart (inertiaAt M (path M e z x y)) (stamp (globe M e z s))) 0 := by
  let b := min 1 (barrier (globe M e z s))
  have h₀ : 0 < b := lt_min one_pos (j.barrier_pos _)
  have h₁ := analytic_globe j s
  have h₂ : AnalyticAt ℝ (fun t => stamp (globe M e z t)) s :=
    (Signal.stamp_analytic _ (globe_positive _ _ _ s)).comp h₁
  refine clock_chart (φ:=fun t => stamp (globe M e z t)) (x:=s) h₂ j.globe_strict (Meter.gain_pos M h₀) ?_ ?_
  · have hr := Meter.radius_pos M e h₀
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show s < s+Meter.radius M e b by linarith))] with t ht hu
    have he := Meter.cubic j h₀ (min_le_left _ _) (s:=s) (min_le_right _ _)
      (sub_pos.mpr (show s<t from ht)) (show t-s ≤ Meter.radius M e b by
        change t < s+Meter.radius M e b at hu
        linarith)
    rwa [add_sub_cancel] at he
  apply ((Signal.projected_analytic M _ (globe_positive _ _ _ s)).comp h₁).congr
  filter_upwards with t
  simp only [Function.comp_apply,j.globe_positions,inertiaAt,path,shift_spread]

/-- Every ordinary launch admits the same cubic observation clock at
every interior time. The parameter ranges over both signs. -/
theorem analytic_chart (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (ht : τ ∈ D) : AnalyticAt ℝ (chart (inertiaAt M f) τ) 0 := by
  obtain ⟨z,j⟩ := start M Q V ho
  obtain ⟨hd,he⟩ := H.unique (j.maximal ho)
  have ha := ht
  rw [hd,←j.motion.globe_range] at ha
  obtain ⟨s,rfl⟩ := ha
  apply (globe_chart j.motion s (M.center Q) (M.center V)).congr
  have hv : Tendsto (fun u : ℝ => stamp (globe M (M.energyOf Q V) z s)+u^3)
      (𝓝 0) (𝓝 (stamp (globe M (M.energyOf Q V) z s))) := by
    simpa only [zero_pow (by decide : 3≠0),add_zero,id_eq] using
      (tendsto_const_nhds (x:=stamp (globe M (M.energyOf Q V) z s))).add
        ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).pow 3)
  filter_upwards [hv.eventually (H.flight.isOpen.mem_nhds ht)] with u hu
  exact congrArg M.spread (he hu).symm

end Impact

end Tidal.LongRange

end ThreeBody.Space
