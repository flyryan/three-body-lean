module

public import ThreeBody.SpatialNamesValues
public import ThreeBody.SpatialAxisSearch

/-! # A fixed triple with just one variable velocity coefficient -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Names
open Enclosures
open Nat.Partrec (Code)
open Nat.Partrec.Code
variable {c : Code} {n k : ℕ}

open Tidal.Isosceles.Example
variable {D : Set ℝ} {f : ℝ → Triple3}

def coefficient (c : Code) : Number := ⟨stream c,value c,represents c⟩

lemma reads (c : Code) : (coefficient c).val = value c := Number.val_eq (represents c)

def bodies := (input 0).system (valid 0)
def X := fromTrio (input 0).X
lemma initial : Ordinary X := (input 0).ordinary (valid 0)

def Y (c : Code) : Trio :=
  (⟨known 1,known 0,known 0⟩,⟨known 0,known 0,(coefficient c).negate.half⟩,
    ⟨known 0,known 0,(coefficient c).half⟩)

lemma read_velocity (c : Code) : Enclosures.points (Y c) = velocities (value c) := by
  simp only [Enclosures.points,Y,vec,Number.val_known,Number.val_half,Number.val_negate,reads]
  apply Prod.ext
  · ext i
    fin_cases i <;> norm_num [velocities,Tidal.Ejection.Line.pt]
  apply Prod.ext <;> ext i <;> fin_cases i <;> norm_num [velocities]

def Launch (c : Code) (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  MaximalFlight bodies.physical (Enclosures.points X) (Enclosures.points (Y c)) D f

lemma launch_iff : Launch c D f ↔ Control (value c) D f := by
  rw [Launch,bodies,X,fromTrio_ok,masses_eq,x_eq,read_velocity]
  exact ⟨fun h => control h (bound _),fun h => h.launch⟩

lemma exists_launch (c : Code) : ∃ D f, Launch c D f := by
  obtain ⟨D,f,h⟩ := exists_control (bound c)
  exact ⟨D,f,launch_iff.mpr h⟩

theorem bounded (H : Launch c D f) :
    Tidal.BoundedPair.Outcome D f ∧
    (∃ n, Enclosures.Partition.stage bodies X (Y c) initial n = true) :=
  ⟨(launch_iff.mp H).outcome,(Enclosures.Partition.detects_iff initial H).mp
    (launch_iff.mp H).outcome⟩

end Names

end ThreeBody.Space
