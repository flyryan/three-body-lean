module

public import ThreeBody.SpaceFlyoutShiftDensity

/-! # Continuity of the launching expression including negative powers -/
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
open Wave.Sparse

lemma freq_pos (hk : k ∈ narrow) : 0 < frequency k := by
  obtain ⟨ha,hb⟩ := abs_le.mp (narrow_iff.mp hk)
  exact Real.sqrt_pos.mpr (by nlinarith only [sq_le_sq' ha hb])

lemma freq_continuous : Continuous frequency := by unfold frequency; fun_prop

lemma mode_continuous (hp : 1 ≤ p) (hk : k ∈ narrow) (m : Mode) :
    ContinuousAt (fun t => m.val (origin p t)) k := by
  have hl := (freq_pos hk).ne'
  have hp' := zero_lt_one.trans_le hp
  have hs : ContinuousAt (fun t => ((origin p t).S : ℂ)) k := by
    simp only [origin]
    have hc := freq_continuous.continuousAt (x:=k)
    fun_prop (disch := assumption)
  have he := hs.zpow₀ m.e (Or.inl (by
    simp only [origin,ne_eq,Complex.ofReal_eq_zero]
    exact (div_ne_zero hp'.ne' hl)))
  have hc := freq_continuous.continuousAt (x:=k)
  simp only [Mode.val]
  refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ he) ?_) continuousAt_const
  · simp only [Wave.State.A,Wave.State.B,origin]
    fun_prop
  · simp only [origin]
    fun_prop

lemma row_continuous (hp : 1 ≤ p) (hk : k ∈ narrow) (r : Row) :
    ContinuousAt (fun t => r.val (origin p t)) k := by
  suffices hb : ∀ l : List Term, ContinuousAt (fun t => Row.total (origin p t) l) k from hb r.data
  intro l
  induction l with
  | nil => exact continuousAt_const (y:=0)
  | cons a l ih =>
    simp only [Row.total_cons,Term.val]
    exact (continuousAt_const.mul (mode_continuous hp hk a.mode)).add ih

lemma series_continuous (hp : 1 ≤ p) (hk : k ∈ narrow) (P : Series) :
    ContinuousAt (fun t => P.val (origin p t)) k := by
  suffices hb : ∀ l : List Band, ContinuousAt (fun t => Series.total (origin p t) l) k from hb P.data
  intro l
  induction l with
  | nil => exact continuousAt_const (y:=0)
  | cons a l ih =>
    have h₀ : ContinuousAt (fun t => ((origin p t).Z:ℂ)) k := by
      have hc := freq_continuous.continuousAt (x:=k)
      have hl := freq_pos hk
      simp only [origin]
      fun_prop (disch := positivity)
    exact ((h₀.pow a.order).mul (row_continuous hp hk a.row)).add ih

def forecast (P : Series) (p k : ℝ) := k + (frequency k)⁻¹ * (P.val (origin p k)).re

theorem forecast_continuous (hp : 1 ≤ p) (P : Series) :
    ContinuousOn (forecast P p) narrow := by
  intro t ht
  exact (continuousAt_id.add (((freq_continuous.continuousAt).inv₀ (freq_pos ht).ne').mul
    (Complex.continuous_re.continuousAt.comp (series_continuous hp ht P)))).continuousWithinAt

end Tidal.Shooting.Shift

end ThreeBody.Space
