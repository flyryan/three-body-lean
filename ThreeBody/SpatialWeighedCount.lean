module

public import ThreeBody.SpatialWeighedLabels

/-! # Counting pair labels and the signs of three scalar components -/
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

variable {r₀ : Prior}

def bits (need : Prop) [Decidable need] : Finset Bool :=
  if need then Finset.univ else {false}

def options (r₀ : Prior) : Finset Label :=
  Finset.univ ×ˢ bits (r₀.energy=none ∧ r₀.spin=none) ×ˢ
    Finset.univ ×ˢ bits (r₀.spin≠some 0)

def limit (r₀ : Prior) : ℕ :=
  if r₀.energy=none ∧ r₀.spin=none then 24 else if r₀.spin=some 0 then 6 else 12

lemma options_count (r₀ : Prior) : (options r₀).card=limit r₀ := by
  by_cases hr : r₀.spin=some 0
  · simp [options,limit,hr,bits]
  by_cases he : r₀.energy=none ∧ r₀.spin=none
  · simp [options,limit,he,bits]
  simp [options,limit,he,hr,bits]

lemma allowed (r₀ : Prior) (i : Data) (k : Fin 3) : (k,signs r₀ i)∈options r₀ := by
  by_cases hr : r₀.spin=some 0
  · simp [options,signs,hr,bits,le_or_gt]
  by_cases he : r₀.energy=none ∧ r₀.spin=none
  · simp [options,signs,he,bits,le_or_gt]
  simp [options,signs,he,hr,bits]

lemma labeled (hx : X.mass=M) (h : r₀.compatible X) :
    ∃ k∈options r₀, label M r₀ X k := by
  obtain ⟨v⟩ := X.view h.1
  obtain ⟨i,hi⟩ := describe v
  obtain ⟨k,hk⟩ := number hx v
  exact ⟨_,allowed r₀ i k,v,i,hi,hk,rfl⟩

end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
