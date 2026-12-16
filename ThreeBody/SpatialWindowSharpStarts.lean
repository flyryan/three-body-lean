module

public import ThreeBody.SpatialWindowSharpCurvature

/-! # Four explicit collinear initial states -/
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


namespace Measurement
namespace Sharp

/-- Four collinear launches of three unit masses, with G=1. -/
def units : Masses := ⟨1,1,1,1,one_pos,one_pos,one_pos,one_pos⟩

def line : E := EuclideanSpace.single 0 1

lemma length : ‖line‖=1 := by simp [line]

def points (a b c : ℝ) : Triple3 := (a • line,b • line,c • line)

def narrow := points 0 1 (-1)
def wide := points 0 2 (-2)

def mid := points 3 0 0
def outwards := points 0 2 (-2)
def inwards := points 0 (-2) 2
def stopped := points 0 0 0

lemma two_starts : Sundman.ordinary narrow ∧ Sundman.ordinary wide := by
  norm_num only [Sundman.ordinary,Gaps.regular,leftGap,rightGap,narrow,wide,points,
    ←sub_smul,←add_smul,norm_smul,length,Real.norm_eq_abs,and_self]

lemma inner (a b c x y z : ℝ) :
    units.relative (points a b c) (points x y z)=
    ((b-a)*(y-x)+(c-b)*(z-y)+(c-a)*(z-x))/3 := by
  simp only [units,Masses.relative,Masses.total,points,←sub_smul,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,length]
  ring

lemma binding (a b c : ℝ) :
    units.binding (points a b c)=1/|b-a|+1/|c-b|+1/|c-a| := by
  simp only [units,Masses.binding,points,←sub_smul,norm_smul,length,Real.norm_eq_abs,mul_one]

def derivative (x : Trial 0) := fun s => 2*dilationAt x.mass x.path s

structure Example (x : Trial 0) (Q V : Triple3) (a b c : ℝ) : Prop where
  mass : x.mass=units
  start : x.start=Q
  speed : x.speed=V
  curve : Curve x.size (derivative x) a b c

lemma realize (h : Sundman.ordinary Q) (V : Triple3) {a b c : ℝ}
    (ha : units.spread Q=a)
    (hb : 2*units.relative Q V=b)
    (hc : 2*(units.spread V-units.binding Q)=c) :
    ∃ x, Example x Q V a b c := by
  obtain ⟨D,f,H⟩ := spatial units Q V h
  exact ⟨⟨units,Q,V,D,f,H,H.flight.origin⟩,rfl,rfl,rfl,by
    rw [←ha,←hb,←hc];exact curvature H⟩

theorem four :
    ∃ u v w y, Example u narrow mid 2 0 7 ∧
      Example v narrow outwards 2 8 11 ∧
      Example w narrow inwards 2 (-8) 11 ∧
      Example y wide stopped 8 0 (-5/2) := by
  have ha : ∃ u, Example u narrow mid 2 0 7 :=
    realize two_starts.1 _ (by norm_num [narrow,Masses.spread,inner])
      (by norm_num [mid,narrow,inner]) (by norm_num [mid,narrow,Masses.spread,inner,binding])
  have hb : ∃ v, Example v narrow outwards 2 8 11 :=
    realize two_starts.1 _ (by norm_num [narrow,Masses.spread,inner])
      (by norm_num [outwards,narrow,inner]) (by norm_num [outwards,narrow,Masses.spread,inner,binding])
  have hc : ∃ w, Example w narrow inwards 2 (-8) 11 :=
    realize two_starts.1 _ (by norm_num [narrow,Masses.spread,inner])
      (by norm_num [inwards,narrow,inner]) (by norm_num [inwards,narrow,Masses.spread,inner,binding])
  have hd : ∃ y, Example y wide stopped 8 0 (-5/2) :=
    realize two_starts.2 _ (by norm_num [wide,Masses.spread,inner])
      (by norm_num [stopped,wide,inner]) (by norm_num [stopped,wide,Masses.spread,inner,binding])
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨w,hw⟩ := hc
  obtain ⟨y,hy⟩ := hd
  exact ⟨u,v,w,y,hu,hv,hw,hy⟩

end Sharp
end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
