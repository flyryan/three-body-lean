module

public import ThreeBody.SpaceSturmPanel
public import ThreeBody.SpaceFlyoutCoulombImpactKnownArithmetic

/-! # Coefficients of the mass classification polynomial -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Classify

/-- The three short coefficient rows of the eliminant. -/
def coeffD (k : ℚ) : Row := [2268,-450,-50000,52500*k]
def coeffL (k r : ℚ) : Row :=
  [63-63*r,-(4215+375*r),525*k*r+7575*k-7500,4500*k]
def coeffS (k r : ℚ) : Row :=
  [2575+125*r,-(525*k*r+7575*k+7500),18000*k]

/-- A polynomial of degree at most ten in the unknown scalar. -/
def base (k r : ℚ) : Row :=
  let b := coeffS k r
  Row.minus
    (Row.times (278784*(4*k-3)^3) (Row.shift 4 (Row.product (coeffL k r) (coeffD k))))
    (Row.times (25*r^2) (Row.product b b))

lemma coeffD_eq (k : ℚ) :
    Row.realize (coeffD k)=Locator.det (C (k:ℝ)) Polynomial.X := by
  simp [coeffD,Row.realize,Locator.det]
  simp only [map_ofNat]
  ring

lemma coeffL_eq (k r : ℚ) :
    Row.realize (coeffL k r)=Locator.large (C (k:ℝ)) (C (r:ℝ)) Polynomial.X := by
  simp [coeffL,Row.realize,Locator.large]
  simp only [map_ofNat]
  ring

lemma coeffS_eq (k r : ℚ) :
    Row.realize (coeffS k r)=Locator.small (C (k:ℝ)) (C (r:ℝ)) Polynomial.X := by
  simp [coeffS,Row.realize,Locator.small]
  simp only [map_ofNat]
  ring

theorem base_eq (k r : ℚ) : Row.realize (base k r)=Locator.equation k r := by
  simp [base,Row.minus_ok,Row.times_ok,Row.shift_ok,Row.product_ok,coeffD_eq,
    coeffL_eq,coeffS_eq,Locator.equation,Locator.test]
  simp only [map_ofNat]
  ring

theorem base_roots (k r : ℚ) : Row.zeros (base k r)=Locator.candidates k r := by
  rw [Row.zeros,base_eq,Locator.candidates]

end Classify

end ThreeBody.Space.RootSigns
