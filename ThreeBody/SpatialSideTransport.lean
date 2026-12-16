module

public import ThreeBody.SpatialSideCorrect

/-! # Computing the comparison in any exact subfield of the reals -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

variable {p q : Shape} {x y : Row}

variable {R S : Type}

def ThreeValues.map (u : R → S) (x : ThreeValues R) : ThreeValues S :=
  (u x.1,u x.2.1,u x.2.2)

def Readout.map (u : R → S) (x : Readout R) : Readout S :=
  ⟨ThreeValues.map u x.length,ThreeValues.map u x.slope,ThreeValues.map u x.speed,u x.signed⟩

lemma map_eq_iff {u : R → S} (hu : Function.Injective u) (x y : ThreeValues R) :
    ThreeValues.map u x = ThreeValues.map u y ↔ x = y := by
  simp only [ThreeValues.map,hu.eq_iff,Prod.ext_iff]

lemma equal_map {u : R → S} (hu : Function.Injective u) (x : ThreeValues R) :
    equal (ThreeValues.map u x) ↔ equal x := by
  simp only [equal,ThreeValues.map,hu.eq_iff]

theorem compare_map [DecidableEq R] [DecidableEq S] {u : R → S} (hu : Function.Injective u)
    (x y : Readout R) :
    compareData (Readout.map u x) (Readout.map u y) = compareData x y := by
  simp only [compareData,Readout.map,ne_eq,map_eq_iff hu,equal_map hu,hu.eq_iff]

def input (P V : Triple3) : Readout ℝ :=
  ⟨(⟪a P,a P⟫,⟪b P,b P⟫,⟪c P,c P⟫),(⟪a P,a V⟫,⟪b P,b V⟫,⟪c P,c V⟫),
    (⟪a V,a V⟫,⟪b V,b V⟫,⟪c V,c V⟫),skew P V⟩

lemma at_input (H : MaximalFlight M P V D f) : key (observed f) = input P V := by
  simp only [key,observed,record,Edge.row,Edge.skew,edge,H.position,H.velocity.deriv,
    input,skew,real_inner_self_eq_norm_sq]

theorem real_verdict (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) :
    Verdict D F f g (compareData (input P V) (input Q W)) := by
  rw [←at_input H,←at_input K]
  exact verdict H K ho hp

end ThreeBody.Space.Sides
