module

public import ThreeBody.SpatialScaleEquivalence

/-! # Transporting the comparison to exact rational arithmetic -/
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
open Sides
open scoped RealInnerProductSpace
namespace QuotientTest

def readReal (x : Values ℚ) : Values ℝ :=
  ⟨ThreeValues.map (fun a : ℚ => (a:ℝ)) x.weights,x.gravity,Readout.map (fun a : ℚ => (a:ℝ)) x.record⟩

lemma read_eq (x y : Readout ℚ) :
    Readout.map (fun a : ℚ => (a:ℝ)) x = Readout.map (fun a : ℚ => (a:ℝ)) y ↔ x=y := by
  cases x
  cases y
  simp only [Readout.map,Readout.mk.injEq,map_eq_iff
    (show Function.Injective (fun a : ℚ => (a:ℝ)) from Rat.cast_injective),Rat.cast_inj]

lemma read_mul (z : ℚ) (x : Readout ℚ) :
    Readout.map (fun a : ℝ => (z:ℝ)*a) (Readout.map (fun a : ℚ => (a:ℝ)) x) =
      Readout.map (fun a : ℚ => (a:ℝ)) (Readout.map (fun a => z*a) x) := by
  simp only [Readout.map,ThreeValues.map,Rat.cast_mul]

theorem read_match (x y : Values ℚ) :
    matchAt (readReal x) (readReal y) ↔ matchAt x y := by
  simp only [matchAt,readReal,ThreeValues.map,←Rat.cast_div,←Rat.cast_mul,
    ←Rat.cast_pow,Rat.cast_inj,read_mul,read_eq]

def reorder {K : Type} (k : Naming) (x : ThreeValues K) : ThreeValues K :=
  match k with
  | .abc => x
  | .bca => (x.2.1,x.2.2,x.1)
  | .cab => (x.2.2,x.1,x.2.1)
  | .acb => (x.1,x.2.2,x.2.1)
  | .bac => (x.2.1,x.1,x.2.2)
  | .cba => (x.2.2,x.2.1,x.1)

lemma reorder_lift (k : Naming) (u : Exact.List3) :
    Exact.lift (reorder k u)=k.apply (Exact.lift u) := by
  cases k <;> rfl

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
