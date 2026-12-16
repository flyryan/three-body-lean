module

public import ThreeBody.SpatialHiddenEnergyNext
public import ThreeBody.SpatialHiddenEnergyWindow

/-! # An order 28 correction of fixed sign on both sides -/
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


namespace Hidden
open Program
open Program.ProofBox (Plan Point sim_ball reaches_sound solve reached reaches read_half stationary_term)
open Program.ProofBox.Free
open scoped Program.ProofBox
open Enclosures
variable {q₁ q₂ : ℝ → ℝ} {d₀ : ℝ}

lemma power (c : ℝ) (i : ℕ) :
    term (fun u => u^26*c) i = if i=26 then c else 0 := by
  rw [term_shift 26 (analyticAt_const (v:=c)),offset,term_const]
  split_ifs <;> first | rfl | omega

/-- The next error is controlled on both sides by the coefficient at 28. -/
theorem remainder (hp : AnalyticAt ℝ (chart q₁ t) 0)
    (hq : AnalyticAt ℝ (chart q₂ t) 0) (h : Jet 25 q₁ t q₂ t)
    (h₂₆ : term (chart q₁ t) 26-term (chart q₂ t) 26=c)
    (h₂₇ : term (chart q₁ t) 27=term (chart q₂ t) 27)
    (h₂₈ : term (chart q₁ t) 28-term (chart q₂ t) 28=d₀) :
    Tendsto (fun u => (chart q₁ t u-chart q₂ t u-u^26*c)/u^28)
      (𝓝[≠] 0) (𝓝 d₀) := by
  let z := fun u => chart q₁ t u-chart q₂ t u-u^26*c
  have ha : AnalyticAt ℝ (fun u : ℝ => u^26*c) 0 :=
    (analyticAt_id.pow 26).mul analyticAt_const
  have hb : AnalyticAt ℝ (fun u => chart q₁ t u-chart q₂ t u) 0 := hp.sub hq
  have hz : AnalyticAt ℝ z 0 := hb.sub ha
  have row (i : ℕ) :
      term z i = term (chart q₁ t) i-term (chart q₂ t) i-(if i=26 then c else 0) := by
    unfold z
    rw [term_sub hb ha,power]
    exact congrArg (fun a => a - if i=26 then c else 0) (term_sub hp hq i)
  have ht : term z 28 = d₀ := by rw [row,h₂₈,ite_eq_right (by decide),sub_zero]
  rw [←ht]
  apply jet_limit hz
  intro i hi
  have hw : term z i=0 := by
    rw [row]
    by_cases hl : i≤25
    · rw [(term_jet _ _ _ _ _).mp h i hl,sub_self,ite_eq_right (by omega),sub_zero]
    rcases (show i=26 ∨ i=27 by omega) with rfl|rfl
    · rw [h₂₆,ite_eq_left rfl,sub_self]
    rw [h₂₇,sub_self,ite_eq_right (by decide),sub_zero]
  exact (div_eq_zero_iff.mp hw).resolve_right (by positivity)

/-- If the next coefficient is negative, the signed ratio is strictly
below its limit for all sufficiently close noncentral observations. -/
lemma from_below (hd : d₀<0)
    (lim : Tendsto (fun u => (chart q₁ t u-chart q₂ t u-u^26*c)/u^28)
      (𝓝[≠] 0) (𝓝 d₀)) :
    ∀ᶠ s in 𝓝[≠] t, (q₁ s-q₂ s)/|s-t|^(26/3:ℝ) < c := by
  rw [←cube_away t,Filter.eventually_map]
  filter_upwards [lim.eventually_lt_const hd,self_mem_nhdsWithin] with u hu hn
  have hp := abs_pos.mpr (show u≠0 from hn)
  have h₂₈ : 0<u^28 := by rw [←(show Even 28 by decide).pow_abs]; exact pow_pos hp _
  have h₂₆ : 0<u^26 := by rw [←(show Even 26 by decide).pow_abs]; exact pow_pos hp _
  rw [add_sub_cancel_left,ordinary_power,div_lt_iff₀ h₂₆,mul_comm c]
  rw [div_lt_iff₀ h₂₈,zero_mul] at hu
  exact sub_neg.mp hu
end Hidden

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
