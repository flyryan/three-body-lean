module

public import ThreeBody.SpatialRayRealization

/-! # Contact variables give all eight scalar measurements -/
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
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)
open Burrau (pair)
open Ejection.Line (pt)

namespace Fork

def outside (M : Masses) (x : E) := outerMass M * Detection.gravity M/‖x‖

def energy (M : Masses) (e : ℝ) (x y : E) :=
  e + outside M x - outerMass M*‖y‖^2/2

def seven (M : Masses) (e : ℝ) (x y d : E) : Imprint :=
  let I := outerMass M * ‖x‖^2
  let D := outerMass M * ⟪x,y⟫
  let h := energy M e x y
  let U := outside M x
  ⟨I,D,signature M,2*e+U-h/5,measuredSquare h,-U*D/I,
    tidalCoeff (signature M) h (tide M x d)⟩

def eighth (M : Masses) (e : ℝ) (x y d : E) :=
  skewCoeff (signature M) (energy M e x y) (tide M x d)
    (curvature M x y) (binding M * octupole M x d)

lemma reading (j : Sight M e D f s d) (hx : jacobi M f s=x) (hy : deriv (jacobi M f) s=y) :
    Augmented (seven M e x y d) (eighth M e x y d) (inertiaAt M f) s := by
  have he : exterior M (f s)=outside M x := by rw [j.exterior_at,hx];rfl
  have hi : inertiaAt M f s=outerMass M*‖x‖^2 := by rw [j.inertia,hx]
  have hd : deriv (inertiaAt M f) s/2=outerMass M*⟪x,y⟫ := by
    rw [←dilationAt,j.expansion,hx,hy]
  have hh : internal M e f s=energy M e x y := by
    rw [internal,Site.inner_energy,energy,he,hy]
  have hf : finite M e f s=2*e+outside M x-energy M e x y/5 := by
    rw [finite,exteriorDatum,he,←hh]
    rfl
  refine ⟨hi.symm,hd.symm,?_⟩
  have hu := j.six
  rw [imprintSkew,hf,rateOf,hh,he,hx,hy,hi,hd] at hu
  exact hu

lemma extra_unique {z z' : Imprint} {p : ℝ → ℝ}
    (h : Augmented z a p s) (k : Augmented z' b p s) : z=z' ∧ a=b :=
  ⟨Imprint.unique h.seven k.seven,(h.2.2.unique k.2.2).2.2.2.2.2⟩

theorem first_reading (M : Masses) (e : ℝ) (hx : 0 < ‖x‖) (y : E) (hd : ‖d‖=1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V D f, MaximalFlight M P V D f ∧ M.energyOf P V=e ∧
      Sight M e D f t d ∧ jacobi M f t=x ∧ deriv (jacobi M f) t=y ∧
      Augmented (seven M e x y d) (eighth M e x y d) (inertiaAt M f) t ∧
      ∀ u ∈ Ico 0 t, u∈D ∧ Sundman.ordinary (f u) := by
  filter_upwards [realize M e hx y hd] with t h
  obtain ⟨P,V,D,f,H,he,j,h₁,h₂,h₃⟩ := h
  exact ⟨P,V,D,f,H,he,j,h₁,h₂,reading j h₁ h₂,h₃⟩

end Fork

end ThreeBody.Space.Tidal.LongRange.Impact
