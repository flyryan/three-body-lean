module

public import ThreeBody.SpatialLongMatchWindow

/-! # Approach to the critical ratio on both sides of a collision -/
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


namespace Resolution
variable {q₁ q₂ : ℝ → ℝ} {d₀ : ℝ}

lemma power (c : ℝ) (i : ℕ) :
    term (fun u => u^24*c) i = if i=24 then c else 0 := by
  rw [term_shift 24 (analyticAt_const (v:=c)),offset,term_const]
  split_ifs <;> first | rfl | omega

/-- The next error is controlled on both sides by the coefficient at 26. -/
theorem remainder (hp : AnalyticAt ℝ (chart q₁ t) 0)
    (hq : AnalyticAt ℝ (chart q₂ t) 0) (h : Jet 23 q₁ t q₂ t)
    (h₂₄ : term (chart q₁ t) 24-term (chart q₂ t) 24=c)
    (h₂₅ : term (chart q₁ t) 25=term (chart q₂ t) 25)
    (h₂₆ : term (chart q₁ t) 26-term (chart q₂ t) 26=d₀) :
    Tendsto (fun u => (chart q₁ t u-chart q₂ t u-u^24*c)/u^26)
      (𝓝[≠] 0) (𝓝 d₀) := by
  let z := fun u => chart q₁ t u-chart q₂ t u-u^24*c
  have ha : AnalyticAt ℝ (fun u : ℝ => u^24*c) 0 :=
    (analyticAt_id.pow 24).mul analyticAt_const
  have hb : AnalyticAt ℝ (fun u => chart q₁ t u-chart q₂ t u) 0 := hp.sub hq
  have hz : AnalyticAt ℝ z 0 := hb.sub ha
  have row (i : ℕ) :
      term z i = term (chart q₁ t) i-term (chart q₂ t) i-(if i=24 then c else 0) := by
    unfold z
    rw [term_sub hb ha,power]
    exact congrArg (fun a => a - if i=24 then c else 0) (term_sub hp hq i)
  have ht : term z 26 = d₀ := by rw [row,h₂₆,ite_eq_right (by decide),sub_zero]
  rw [←ht]
  apply jet_limit hz
  intro i hi
  have hw : term z i=0 := by
    rw [row]
    by_cases hl : i≤23
    · rw [(term_jet _ _ _ _ _).mp h i hl,sub_self,ite_eq_right (by omega),sub_zero]
    rcases (show i=24 ∨ i=25 by omega) with rfl|rfl
    · rw [h₂₄,ite_eq_left rfl,sub_self]
    rw [h₂₅,sub_self,ite_eq_right (by decide),sub_zero]
  exact (div_eq_zero_iff.mp hw).resolve_right (by positivity)

/-- If the next coefficient is positive, the signed ratio is strictly
above its limit for all sufficiently close noncentral observations. -/
lemma from_above (hd : 0<d₀)
    (lim : Tendsto (fun u => (chart q₁ t u-chart q₂ t u-u^24*c)/u^26)
      (𝓝[≠] 0) (𝓝 d₀)) :
    ∀ᶠ s in 𝓝[≠] t, c < (q₁ s-q₂ s)/(s-t)^8 := by
  rw [←cube_away t,Filter.eventually_map]
  filter_upwards [lim.eventually_const_lt hd,self_mem_nhdsWithin] with u hu hn
  have hp := abs_pos.mpr (show u≠0 from hn)
  have h₂₆ : 0<u^26 := by rw [←(show Even 26 by decide).pow_abs]; exact pow_pos hp _
  have h₂₄ : 0<u^24 := by rw [←(show Even 24 by decide).pow_abs]; exact pow_pos hp _
  rw [add_sub_cancel_left,←pow_mul,lt_div_iff₀ h₂₄,mul_comm c]
  rw [lt_div_iff₀ h₂₆,zero_mul] at hu
  exact sub_pos.mp hu

end Resolution

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
