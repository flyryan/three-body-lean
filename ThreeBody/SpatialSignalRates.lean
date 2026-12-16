module

public import ThreeBody.SpatialSignalForces
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Ordinary derivative rules for the three coordinates and inverse distances -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open scoped RealInnerProductSpace

variable {M : Masses} {f : ℝ → Triple3} {e t : ℝ}

lemma inverse_rate {r : ℝ → E} {v : E} (hr : HasDerivAt r v t) (h : r t ≠ 0) :
    HasDerivAt (fun u => ‖r u‖⁻¹) (-⟪r t,v⟫*(‖r t‖⁻¹)^3) t := by
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hd := hr.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  convert! hd.inv hn using 1
  rw [inv_pow]
  field_simp

lemma projected {v : E} {r : ℝ → E} (h : HasDerivAt r v t) (i : Fin 3) :
    HasDerivAt (fun u => r u i) (v i) t :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp_hasDerivAt t h

lemma by_body {w : Triple3} (h : HasDerivAt f w t) :
    HasDerivAt (fun u => (f u).1) w.1 t ∧
    HasDerivAt (fun u => (f u).2.1) w.2.1 t ∧
    HasDerivAt (fun u => (f u).2.2) w.2.2 t := by
  have hh := (ContinuousLinearMap.snd ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h
  exact ⟨(ContinuousLinearMap.fst ℝ E (E × E)).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hh,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hh⟩

end ThreeBody.Space.Signal
