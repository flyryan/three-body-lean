module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoSixteen

/-! # Analytic Cartesian coordinates at binary contacts -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
lemma triple_chart {p : ℝ → Triple3} {x : ℝ} (hφ : AnalyticAt ℝ φ x)
    (hi : StrictMono φ) (ha : 0 < a)
    (hl : ∀ᶠ t in 𝓝[>] x, a*(t-x)^3 ≤ φ t - φ x)
    (hf : AnalyticAt ℝ (fun t => p (φ t)) x) :
    AnalyticAt ℝ (fun u : ℝ => p (φ x+u^3)) 0 := by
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

lemma positions_chart (j : Run M e z) (s : ℝ) (x y : E) :
    AnalyticAt ℝ (fun u : ℝ => path M e z x y (stamp (globe M e z s)+u^3)) 0 := by
  let b := min 1 (barrier (globe M e z s))
  have h₀ : 0 < b := lt_min one_pos (j.barrier_pos _)
  have h₁ := analytic_globe j s
  have h₂ : AnalyticAt ℝ (fun t => stamp (globe M e z t)) s :=
    (Signal.stamp_analytic _ (globe_positive _ _ _ s)).comp h₁
  refine triple_chart (p:=path M e z x y) (φ:=fun t => stamp (globe M e z t)) (x:=s) h₂ j.globe_strict (Meter.gain_pos M h₀) ?_ ?_
  · have hr := Meter.radius_pos M e h₀
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show s < s+Meter.radius M e b by linarith))] with t ht hu
    have he := Meter.cubic j h₀ (min_le_left _ _) (s:=s) (min_le_right _ _)
      (sub_pos.mpr (show s<t from ht)) (show t-s ≤ Meter.radius M e b by
        change t < s+Meter.radius M e b at hu
        linarith)
    rwa [add_sub_cancel] at he
  have hu : AnalyticAt ℝ (fun p : Sphere => p.2.2⁻¹ • p.1) (globe M e z s) :=
    ContDiffAt.analyticAt ((contDiffAt_snd.snd.inv (globe_positive _ _ _ s).ne').smul contDiffAt_fst)
  have hp : AnalyticAt ℝ (ThreeBody.Space.projected M) (globe M e z s) :=
    (Signal.analytic_position M _).comp hu
  have ht : AnalyticAt ℝ (fun t => x + stamp (globe M e z t) • y) s :=
    analyticAt_const.add (h₂.smul analyticAt_const)
  have hd : AnalyticAt ℝ diag (x + stamp (globe M e z s) • y) :=
    ContDiffAt.analyticAt (by unfold diag; fun_prop)
  apply ((hp.comp h₁).add (hd.comp (f:=fun t => x + stamp (globe M e z t) • y) ht)).congr
  filter_upwards with t
  simp only [Pi.add_apply, Function.comp_apply,j.globe_positions,path,shiftBy]

/-- Every ordinary launch admits a Cartesian cubic observation clock at
every interior time. The parameter ranges over both signs. -/
theorem positions (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (ht : τ ∈ D) : AnalyticAt ℝ (fun u : ℝ => f (τ + u^3)) 0 := by
  obtain ⟨z,j⟩ := start M Q V ho
  obtain ⟨hd,he⟩ := H.unique (j.maximal ho)
  have ha := ht
  rw [hd,←j.motion.globe_range] at ha
  obtain ⟨s,rfl⟩ := ha
  apply (positions_chart j.motion s (M.center Q) (M.center V)).congr
  have hv : Tendsto (fun u : ℝ => stamp (globe M (M.energyOf Q V) z s)+u^3)
      (𝓝 0) (𝓝 (stamp (globe M (M.energyOf Q V) z s))) := by
    simpa only [zero_pow (by decide : 3≠0),add_zero,id_eq] using
      (tendsto_const_nhds (x:=stamp (globe M (M.energyOf Q V) z s))).add
        ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).pow 3)
  filter_upwards [hv.eventually (H.flight.isOpen.mem_nhds ht)] with u hu
  exact (he hu).symm

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
