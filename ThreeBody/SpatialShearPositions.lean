module

public import ThreeBody.SpatialShearEnergy
public import ThreeBody.SpatialShearGlobal

/-! # A fixed line of three equal masses -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


def lineUp : Triple3 := ((1026:ℝ) • base, (-(1/2):ℝ) • base, (1/2:ℝ) • base)
def coast (p : ℝ) : Triple3 := (p • base, 0, 0)
def ray (s : ℝ) : E := s • base + normal
def transverse (p s : ℝ) := (2736/1403569:ℝ)*p*s/(1+s^2)
def correction (p s : ℝ) : E := transverse p s • ray s
def initial (p s : ℝ) := shift mass (coast p) (correction p s)
  ((-(1/1368):ℝ) • correction p s)

lemma vector_pair : pair lineUp = base := by
  rw [pair,lineUp,←sub_smul]
  norm_num

lemma vector_outer : Flyout.offset mass lineUp = (1026:ℝ) • base := by
  rw [Flyout.offset,vector_pair,lineUp]
  norm_num [Flyout.right,mass]

lemma coast_pair (p : ℝ) : pair (coast p) = 0 := by simp [coast,pair]

lemma coast_outer (p : ℝ) : Flyout.offset mass (coast p) = p • base := by
  rw [Flyout.offset,coast_pair,coast];simp

lemma ordinary : Sundman.ordinary lineUp := by
  rw [ordinary_edges]
  have ha (x y : E) (h : x 0 ≠ y 0) : x - y ≠ 0 :=
    fun he => h (congrArg (fun z : E => z 0) (sub_eq_zero.mp he))
  refine ⟨ha _ _ ?_,ha _ _ ?_,ha _ _ ?_⟩ <;> norm_num [lineUp,base]

lemma coast_repeats (p : ℝ) : RepeatTest mass lineUp (coast p) := by
  have h₁ : moment (pair lineUp) (pair (coast p)) = 0 := by
    rw [coast_pair]; simp [moment]
  refine ⟨h₁,Or.inl ⟨(LongRange.axial_median mass (moment_self _)).mpr ?_,
    (LongRange.axial_median mass h₁).mpr ?_⟩⟩
  · rw [vector_pair,vector_outer,area_right,moment_self,smul_zero]
  rw [vector_pair,coast_outer,area_right,moment_self,smul_zero]

lemma initial_zero (p : ℝ) : initial p 0 = coast p := by
  simp [initial,correction,transverse,Retune.shift_zero]

lemma initial_pair (p s : ℝ) : pair (initial p s) = correction p s := by
  rw [initial,shift_pair,coast_pair,zero_add]

lemma initial_outer (p s : ℝ) : Flyout.offset mass (initial p s) =
    p • base + (-(1/1368):ℝ) • correction p s := by
  rw [initial,shift_outer,coast_outer]

lemma initial_continuous (p : ℝ) : Continuous (initial p) := by
  have hh : Continuous (transverse p) := by
    unfold transverse
    refine Continuous.div (by fun_prop) (by fun_prop) (fun _ => ?_)
    positivity
  have hc : Continuous (correction p) := hh.smul (by unfold ray; fun_prop)
  exact (Retune.shift_cont mass (coast p)).comp
    (f:=fun s => (correction p s, (-(1/1368):ℝ) • correction p s))
    (hc.prodMk (hc.const_smul (-(1/1368):ℝ)))

end Example

end Tidal.Shear

end ThreeBody.Space
