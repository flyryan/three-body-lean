module

public import ThreeBody.SpatialHiddenEnergyWindow

/-! # The critical noise constant of a first difference -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Measurement
variable {q₁ q₂ : ℝ → ℝ} {ρ κ : ℝ}

/-- At a fixed multiple of the natural power of the observation
window, ambiguity above the critical constant and an endpoint test below. -/
def Threshold (q₁ q₂ : ℝ → ℝ) (t ρ C₀ : ℝ) : Prop :=
  (∀ κ, C₀ < κ → Tie q₁ q₂ t κ ρ) ∧
  (∀ κ, 0 ≤ κ → κ < C₀ → Clear q₁ q₂ t κ ρ)

lemma rate (he : q₁ t=q₂ t) (hρ : 0 ≤ ρ) (hc : 0 < c)
    (lim : Tendsto (fun s => |q₁ s-q₂ s|/|s-t|^ρ) (𝓝[≠] t) (𝓝 c)) :
    Threshold q₁ q₂ t ρ (c/2) := by
  constructor
  · intro κ hk
    exact near he hρ (by linarith) ((lim.eventually_lt_const
      (show c < 2*κ by linarith)).mono (fun _ h => h.le))
  intro κ _ hk
  exact far (lim.eventually_const_lt (show 2*κ < c by linarith))

/-- The boundary constant is unique, including cases where the response
at equality itself depends on higher-order terms. -/
theorem unique (ha : 0<a) (hb : 0<b)
    (h : Threshold q₁ q₂ t ρ a) (j : Threshold q₁ q₂ t ρ b) : a=b := by
  rcases lt_trichotomy a b with hab|hab|hab
  · exact (incompatible (h.1 ((a+b)/2) (by linarith))
      (j.2 _ (by positivity) (by linarith))).elim
  · exact hab
  exact (incompatible (j.1 ((a+b)/2) (by linarith))
    (h.2 _ (by positivity) (by linarith))).elim

lemma power (u : ℝ) (n : ℕ) : |u^3|^((n:ℝ)/3)=|u^n| := by
  rw [abs_pow,←Real.rpow_natCast_mul (abs_nonneg u),
    show ((3:ℕ):ℝ)*((n:ℝ)/3)=(n:ℝ) by ring, Real.rpow_natCast, abs_pow]

lemma first_term (h₁ : AnalyticAt ℝ (chart q₁ t) 0) (h₂ : AnalyticAt ℝ (chart q₂ t) 0)
    (h : ∀ i<n, term (chart q₁ t) i=term (chart q₂ t) i)
    (hn : term (chart q₁ t) n-term (chart q₂ t) n=c) :
    Tendsto (fun s => |q₁ s-q₂ s|/|s-t|^((n:ℝ)/3)) (𝓝[≠] t) (𝓝 |c|) := by
  have hp : AnalyticAt ℝ (fun u => chart q₁ t u-chart q₂ t u) 0 := h₁.sub h₂
  have he : ∀ i<n, iteratedDeriv i (fun u => chart q₁ t u-chart q₂ t u) 0=0 := by
    intro i hi
    have he' : term (fun u => chart q₁ t u-chart q₂ t u) i=0 := by
      rw [term_sub h₁ h₂,h i hi,sub_self]
    exact (div_eq_zero_iff.mp he').resolve_right (by positivity)
  have hh : Tendsto (fun u => (chart q₁ t u-chart q₂ t u)/u^n) (𝓝[≠] 0)
      (𝓝 (term (fun u => chart q₁ t u-chart q₂ t u) n)) := jet_limit hp he
  rw [term_sub h₁ h₂,hn] at hh
  rw [←cube_away t,tendsto_map'_iff]
  simpa only [Function.comp_def,add_sub_cancel_left,power,abs_div,chart] using hh.abs

end Measurement

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
