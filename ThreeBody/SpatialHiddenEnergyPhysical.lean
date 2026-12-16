module

public import ThreeBody.SpatialHiddenEnergyEquality
public import ThreeBody.SpatialHiddenEnergyRemainder

/-! # A critical window distinguishes opposite energy signs -/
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
variable {side : Bool} {x₀ : Point 12} {R₀ S₀ ℓ₀ : ℝ}
variable (j : Launch (datumA x₀) M R₀ ℓ t Q V D f)
    (l : Launch (datumB x₀) N S₀ ℓ₀ t P W F g)
include j l

lemma delta28 :
    term (chart (inertiaAt M f) t) 28-term (chart (inertiaAt N g) t) 28=nextGap x₀ := by
  rw [←read_half _ (inputA x₀) rfl rfl j (le_refl 28),
    ←read_half _ (inputB x₀) rfl rfl l (le_refl 28)]
  rfl

lemma leading_limit (h : Root side x₀) :
    Tendsto (fun s => (inertiaAt M f s-inertiaAt N g s)/|s-t|^(26/3:ℝ))
      (𝓝[≠] t) (𝓝 (terminal x₀)) := by
  have hp := analytic_chart j.run.maximal j.run.ordinary j.run.sight.here
  have hq := analytic_chart l.run.maximal l.run.ordinary l.run.sight.here
  have hc := (jet_flat hp hq).mp (h.match25 j l)
  have hh : Tendsto (fun u : ℝ => (chart (inertiaAt M f) t u -
      chart (inertiaAt N g) t u)/u^26) (𝓝[≠] 0)
      (𝓝 (term (fun u => chart (inertiaAt M f) t u-chart (inertiaAt N g) t u) 26)) :=
    jet_limit (n:=26) (hp.sub hq) (fun i hi => hc i (by omega))
  rw [term_sub hp hq,Root.delta26 j l] at hh
  rw [←cube_away t,tendsto_map'_iff]
  simpa only [Function.comp_def,add_sub_cancel_left,ordinary_power,chart] using hh

open Measurement

/-- The same pair gives the leading coefficient and the two exact
decisions at the critical window size. -/
theorem actual (h : Root side x₀) (he : reached (10^15) (nextFloor side) (nextGap x₀)) :
    Critical (inertiaAt M f) (inertiaAt N g) t 26 (terminal x₀) ∧
      (if side then Measurement.Clear (inertiaAt M f) (inertiaAt N g) t (|terminal x₀|/2) (26/3)
       else Measurement.Tie (inertiaAt M f) (inertiaAt N g) t (|terminal x₀|/2) (26/3)) := by
  have hp := analytic_chart j.run.maximal j.run.ordinary j.run.sight.here
  have hq := analytic_chart l.run.maximal l.run.ordinary l.run.sight.here
  have hn : nextGap x₀ < 0 := by
    cases side <;> norm_num [reached,nextFloor] at he <;> linarith only [he]
  have hm := h.match25 j l
  have hg := Root.delta26 j l
  have prev : ∀ i<26, term (chart (inertiaAt M f) t) i=term (chart (inertiaAt N g) t) i :=
    fun i hi => (term_jet _ _ _ _ _).mp hm i (by omega)
  have hl := first_term hp hq prev hg
  refine ⟨⟨by decide,prev,hg,h.strict_gap,hl,rate hm.size (by positivity)
    (abs_pos.mpr h.strict_gap) hl⟩,?_⟩
  have hz : term (chart (inertiaAt M f) t) 27=term (chart (inertiaAt N g) t) 27 := by
    rw [stationary_term rfl rfl j (by decide : 27%2=1),
      stationary_term rfl rfl l (by decide : 27%2=1)]
  have hd := from_below hn (remainder hp hq hm hg hz (delta28 j l))
  have ha := critical_case hm.size (by norm_num : (0:ℝ) ≤ 26/3) (leading_limit j l h) hd
  have hs := h.separation
  cases side
  · apply ha.1
    norm_num [reached,lastFloor] at hs
    linarith only [hs]
  apply ha.2
  norm_num [reached,lastFloor] at hs
  linarith only [hs]
end Hidden

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
