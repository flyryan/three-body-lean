module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltRun
public import ThreeBody.SpaceFlyoutCoulombImpactRowSeventeen

/-! # A two-sided separation law in ordinary physical time -/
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
namespace Tilted
def RatioAt (p q : ℝ → ℝ) (t s : ℝ) := (p s-q s)/|s-t|^(20/3:ℝ)

/-- Exact order of separation in the signed clock, and the corresponding
two-sided limit in ordinary physical time. -/
structure Difference (p q : ℝ → ℝ) (t : ℝ) : Prop where
  same : Jet 19 p t q t
  split : ¬ Jet 20 p t q t
  first : term (chart p t) 20-term (chart q t) 20=gap
  limit : Tendsto (RatioAt p q t) (𝓝[≠] t) (𝓝 gap)

lemma power_law (u : ℝ) : |u^3|^(20/3:ℝ)=u^20 := by
  rw [abs_pow,←Real.rpow_natCast_mul (abs_nonneg u),
    show ((3:ℕ):ℝ)*(20/3:ℝ)=((20:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    (show Even 20 by decide).pow_abs]

lemma compare (hp : AnalyticAt ℝ (chart p t) 0) (hq : AnalyticAt ℝ (chart q t) 0)
    (ha : ∀ n≤20, term (chart p t) n=one.coefficient n)
    (hb : ∀ n≤20, term (chart q t) n=two.coefficient n) : Difference p q t := by
  have same : Jet 19 p t q t := by
    rw [term_jet]
    intro n hn
    rw [ha _ (by omega),hb _ (by omega),agreement hn]
  have top : term (chart p t) 20-term (chart q t) 20=gap := by
    rw [ha _ le_rfl,hb _ le_rfl]
    exact delta20
  refine ⟨same,?_,top,?_⟩
  · intro j
    have hs := (term_jet p q t t 20).mp j 20 le_rfl
    rw [hs,sub_self] at top
    linarith only [top,gap_bounds.1]
  have h := (jet_flat hp hq).mp same
  have hh : Tendsto (fun u => (chart p t u-chart q t u)/u^20) (𝓝[≠] 0)
      (𝓝 (term (fun u => chart p t u-chart q t u) 20)) :=
    jet_limit (n:=20) (hp.sub hq) (fun i hi => h i (by omega))
  rw [term_sub hp hq,top] at hh
  rw [←cube_away t,tendsto_map'_iff]
  simpa only [Function.comp_def,RatioAt,add_sub_cancel_left,power_law,chart] using hh

lemma Difference.sandwich (h : Difference p q t) :
    ∀ᶠ s in 𝓝[≠] t,
      34263/100000000*|s-t|^(20/3:ℝ)<p s-q s ∧
      p s-q s<34264/100000000*|s-t|^(20/3:ℝ) := by
  filter_upwards [h.limit.eventually (Ioo_mem_nhds gap_bounds.1 gap_bounds.2),
    self_mem_nhdsWithin] with s hs ne
  have hpos := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (show s≠t from ne))) (20/3)
  exact ⟨(lt_div_iff₀ hpos).mp hs.1,(div_lt_iff₀ hpos).mp hs.2⟩

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
