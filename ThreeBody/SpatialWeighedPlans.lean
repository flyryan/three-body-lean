module

public import ThreeBody.SpatialSimilarityLeast

/-! # Six, five, four or three scalar orders when the masses and gravity are supplied -/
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


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}

/-- Supplied energy and squared angular momentum. Each may be omitted. -/
structure Prior where
  energy : Option ℝ
  spin : Option ℝ

namespace Prior
variable (r₀ : Prior)

def holds (E S : ℝ) : Prop :=
  (∀ x, r₀.energy=some x → E=x) ∧ (∀ x, r₀.spin=some x → S=x)

def rows : List ℕ :=
  match r₀.energy,r₀.spin with
  | none,none => [0,3,6,8,10,16]
  | some _,none => [0,3,6,10,16]
  | none,some s => if s=0 then [0,3,6,10] else [0,3,6,10,16]
  | some _,some s => if s=0 then [0,3,10] else [0,3,10,16]

lemma basic : 0∈r₀.rows ∧ 3∈r₀.rows ∧ 10∈r₀.rows ∧
    (r₀.energy=none ∨ r₀.spin=none → 6∈r₀.rows) ∧
    (r₀.energy=none → r₀.spin=none → 8∈r₀.rows) ∧
    (r₀.spin≠some 0 → 16∈r₀.rows) := by
  rcases r₀ with ⟨_|e,_|s⟩ <;> simp [rows] <;> split <;> simp_all

lemma higher (hk : n∈r₀.rows) : n≤16 := by
  rcases r₀ with ⟨_|e,_|s⟩ <;> simp [rows] at hk
  all_goals try split at hk <;> simp at hk
  all_goals omega

def reads (J H : Coeff) := ∀ k∈r₀.rows, J k=H k

def compatible (X : Trial t) := X.hit ∧ r₀.holds X.energy X.spin

lemma same_energy {E E' S S' : ℝ} (hu : r₀.holds E S) (hv : r₀.holds E' S')
    (he : r₀.energy≠none) : E=E' := by
  cases hx : r₀.energy with
  | none => contradiction
  | some x => exact (hu.1 _ hx).trans (hv.1 _ hx).symm

lemma same_spin {E E' S S' : ℝ} (hu : r₀.holds E S) (hv : r₀.holds E' S')
    (hs : r₀.spin≠none) : S=S' := by
  cases hx : r₀.spin with
  | none => contradiction
  | some x => exact (hu.2 _ hx).trans (hv.2 _ hx).symm

end Prior

end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
