module

public import ThreeBody.SpatialAllRowsFits
public import ThreeBody.SpatialSignalRecord

/-! # Rational polynomials for coefficient differences at every order -/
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


open Program (input coefficient batch)
variable {J : ℕ → ℝ} {K : ℝ → ℝ → Prop}

namespace Formula

open MvPolynomial

/-- Two copies of the eleven variables, one per collision. -/
abbrev Slot := Bool × Fin 11
abbrev Poly := MvPolynomial Slot ℚ

local instance : Program.Engine Poly :=
  ⟨Nat.cast,(· + ·),(· - ·),(· * ·),fun p n => p * MvPolynomial.C ((n:ℚ)⁻¹)⟩

def vars (b : Bool) : Program.Input Poly :=
  ⟨MvPolynomial.X (b,0),MvPolynomial.X (b,1),MvPolynomial.X (b,2),MvPolynomial.X (b,3),MvPolynomial.X (b,4),MvPolynomial.X (b,5),
    MvPolynomial.X (b,6),MvPolynomial.X (b,7),MvPolynomial.X (b,8),MvPolynomial.X (b,9),MvPolynomial.X (b,10)⟩

def vector (i : Data) : Fin 11 → ℝ :=
  ![i.I,i.Λ,i.z,i.p,i.y,i.V,i.a,i.g,i.h,i.w,i.r]

def instanceAt (i j : Data) (s : Slot) := if s.1 then vector j s.2 else vector i s.2

def Rel (x : Slot → ℝ) (p : Poly) (u : ℝ) := aeval x p=u

lemma simulate (x : Slot → ℝ) : Program.Sim (Rel x) := by
  constructor
  · intro n
    exact map_natCast (aeval (R:=ℚ) x) n
  · intro p q a b ha hb
    change aeval x (p+q)=a+b
    rw [map_add,ha,hb]
  · intro p q a b ha hb
    change aeval x (p-q)=a-b
    rw [map_sub,ha,hb]
  · intro p q a b ha hb
    change aeval x (p*q)=a*b
    rw [map_mul,ha,hb]
  intro p a n h
  change aeval x (p * MvPolynomial.C ((n:ℚ)⁻¹))=a/n
  rw [map_mul,h,aeval_C,div_eq_mul_inv]
  simp

lemma left (i j : Data) :
    Program.Reads (Rel (instanceAt i j)) (vars false) (input i) := by
  constructor <;> simp only [Rel,vars,input,aeval_X] <;> rfl

lemma right (i j : Data) :
    Program.Reads (Rel (instanceAt i j)) (vars true) (input j) := by
  constructor <;> simp only [Rel,vars,input,aeval_X] <;> rfl

def difference (n : ℕ) := coefficient (vars false) n-coefficient (vars true) n

theorem evaluate (i j : Data) (n : ℕ) :
    aeval (instanceAt i j) (difference n)=record i n-record j n := by
  rw [difference,map_sub]
  exact congrArg₂ (· - ·) ((simulate _).agree_batch (left i j) (le_refl n))
    ((simulate _).agree_batch (right i j) (le_refl n))

end Formula

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
