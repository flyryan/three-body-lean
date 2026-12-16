module

public import ThreeBody.SpaceFlyoutCoulombImpactDiffIntegral

/-! # Extracting one more force coefficient from analytic traces -/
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

lemma Flat.beyond (h : Flat n p) (ha : AnalyticAt ℝ p 0) :
    ∃ a, Lead (n+1) p a :=
  ⟨_,jet_limit (n:=n+1) ha fun _ hi => h _ (Nat.le_of_lt_succ hi)⟩

lemma Jet.sensor_next (h : Jet (n+5) p τ q τ)
    (j : RecordAt p τ) (k : RecordAt q τ) :
    ∃ a, Diff τ n (sensor p) (sensor q) a := by
  have h₀ := (jet_flat j.analytic k.analytic).mp h
  obtain ⟨a,ha⟩ := h₀.next.beyond (j.analytic.sub k.analytic).deriv
  obtain ⟨b,hb⟩ := h₀.next.next.beyond (j.analytic.sub k.analytic).deriv.deriv
  have he : deriv (chart p τ-chart q τ) =ᶠ[𝓝 0]
      deriv (chart p τ)-deriv (chart q τ) := by
    filter_upwards [j.analytic.eventually_analyticAt,k.analytic.eventually_analyticAt] with u h₁ h₂
    exact deriv_sub h₁.differentiableAt h₂.differentiableAt
  have hm := (Tendsto.sub hb (Tendsto.const_mul 2 ha)).div_const 18
  refine ⟨_,hm.congr' ?_⟩
  filter_upwards [he.deriv.filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds,j.acceleration,k.acceleration,
    j.velocity.filter_mono nhdsWithin_le_nhds,k.velocity.filter_mono nhdsWithin_le_nhds,
    j.analytic.deriv.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    k.analytic.deriv.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with u hh h₁ hp hq dv dw hv hw h₀'
  have hn : u≠0 := h₀'
  rw [hh,h₁,Pi.sub_apply,deriv_sub hv.differentiableAt hw.differentiableAt,hp,hq,dv,dw,
    sample,sample,pow_add,pow_add]
  field_simp
  ring

lemma Diff.sample_limit (h : Diff τ n (sensor p) (sensor q) a) :
    Lead (n+2) (fun u => sample p τ u-sample q τ u) a := by
  apply Tendsto.congr' _ h
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hn : u≠0 := hu
  rw [sample,sample,pow_add]
  field_simp

lemma Jet.diff_sensor (h : Jet (n+6) p τ q τ)
    (j : RecordAt p τ) (k : RecordAt q τ) :
    Diff τ n (sensor p) (sensor q) 0 := by
  have hl := Jet.read (n:=n+2) j k h
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hn : u≠0 := hu
  rw [sample,sample,pow_add]
  field_simp

lemma Jet.raise (h : Jet (n+5) p τ q τ)
    (j : RecordAt p τ) (k : RecordAt q τ)
    (ha : Diff τ n (sensor p) (sensor q) a) :
    Jet (n+6) p τ q τ ↔ a=0 := by
  refine ⟨fun h' => ha.uniq (h'.diff_sensor j k),?_⟩
  rintro rfl
  exact (jet_iff_read (n:=n+2) j k).mpr
    ⟨h.size,Jet.rate (n:=n+1) j k h,ha.sample_limit⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
