module

public import ThreeBody.SpaceFlyoutShiftEngine
public import ThreeBody.SpaceFlyoutPeriRequest

/-! # The requested speed or energy and the observed limiting spin -/
@[expose] public section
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
  {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Wave.Sparse Wave.Numerical Enclosures
namespace Probe
variable {n N i : ℕ} {lo hi q : ℚ} {ia ib ix : Ball} {z₀ : Wave.Numerical.Request}
  {F : Wave.Numerical.Formula} {w₀ : Query}

open Depth.Demand

lemma input_ok (hw : w₀.valid = true) (hk : |k| ≤ 1/100) (n : ℕ) :
    (w₀.input n).Matches n (schedule w₀ k) k := by
  have h₀ := respects hw hk
  cases w₀ with
  | speed p => exact point_ok n p
  | energy e =>
    change Holds n (point n e) (mass.energyOf initial (Tilt.velocity _ _))
    rw [show mass.energyOf initial (Tilt.velocity (schedule (.energy e) k) k) = e from h₀]
    exact point_ok n e

/-- This predicate makes existence part of the statement, and quantifies
over every maximal motion of the requested initial data. -/
def Produces (w : Query) (k r : ℝ) : Prop :=
  let p := schedule w k
  1 ≤ p ∧ |k| ≤ 1/100 ∧ asks w p k ∧
    (∃ D f, MaximalFlight mass initial (Tilt.velocity p k) D f) ∧
    ∀ D f, MaximalFlight mass initial (Tilt.velocity p k) D f →
      (∀ t ≥ 0, t ∈ D) ∧ Tendsto (signed f) atTop (𝓝 r)

theorem produces_iff (hw : w₀.valid = true) :
    Produces w₀ k r ↔ Tune.Matches (schedule w₀) r k := by
  constructor
  · rintro ⟨hp,hk,_,⟨D,f,g⟩,h₀⟩
    have R : Trial (schedule w₀ k) k D f := ⟨g,hp,hk⟩
    exact ⟨hk,tendsto_nhds_unique R.signed_limit (h₀ D f g).2⟩
  · rintro ⟨hk,rfl⟩
    have hp := (Depth.Demand.curve hw).fast k
    obtain ⟨F⟩ := (Depth.Demand.curve hw).pull hk
    refine ⟨hp,hk,respects hw hk,⟨_,_,F.trial.run⟩,?_⟩
    intro D f H₀
    have R : Trial (schedule w₀ k) k D f := ⟨H₀,hp,hk⟩
    exact ⟨fun t ht => R.tail.future ht,R.signed_limit⟩

theorem exists_unique (hw : w₀.valid = true) (hr : |r| ≤ 1/200000) :
    ∃! k, Produces w₀ k r := by
  simp only [produces_iff hw]
  exact (dial_ok hw).inverse (hr.trans (by norm_num))

theorem solve_small (hw : w₀.valid = true) (hr : |r| ≤ 1/200000)
    (h : Produces w₀ k r) : |k| ≤ 1/100000 := by
  obtain ⟨hk,he⟩ := (produces_iff hw).mp h
  obtain ⟨F⟩ := (Depth.Demand.curve hw).pull hk
  have hh := Cost.finish F.trial
  rw [he] at hh
  have hv := hh.trans (show 1/(200000*schedule w₀ k) ≤ 1/200000 by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith only [(Depth.Demand.curve hw).fast k])
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hr).1,(abs_le.mp hr).2]

end Probe

end Tidal.Shooting.Shift

end ThreeBody.Space
