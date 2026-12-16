module

public import ThreeBody.SpatialAllRowsFormula

/-! # A uniform finite test for equality on any selected set of orders -/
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

/-- Finite determination even if only a specified subset of the
coefficients may be used. The bound can depend on that subset. -/
def Determines (A : Set ℕ) (n : ℕ) : Prop :=
  ∀ i j : Data, (∀ m∈A, m≤n → record i m=record j m) → ∀ m∈A, record i m=record j m

theorem finite_test (A : Set ℕ) : ∃ n, Determines A n := by
  classical
  let b := fun m => if m∈A then Formula.difference m else 0
  obtain ⟨n,hn⟩ := Signal.finite_ideal b
  refine ⟨n,?_⟩
  intro i j h m hm
  let φ := (MvPolynomial.aeval (R:=ℚ) (Formula.instanceAt i j)).toRingHom
  have he (l : ℕ) : b l ∈ RingHom.ker φ ↔ (l∈A → record i l=record j l) := by
    rw [RingHom.mem_ker]
    by_cases hl : l∈A
    · change MvPolynomial.aeval (Formula.instanceAt i j) (b l)=0 ↔ _
      rw [show b l=Formula.difference l by simp [b,hl],Formula.evaluate,sub_eq_zero]
      simp [hl]
    simp [b,hl]
  exact (he m).mp (hn (RingHom.ker φ) (fun l hl => (he l).mpr (fun ha => h l ha hl)) m) hm

/-- One finite prefix determines every later coefficient, uniformly on
all eleven-tuples, even those that fail the physical conditions. -/
theorem finite_prefix :
    ∃ n : ℕ, ∀ i j : Data, (∀ m≤n, record i m=record j m) → record i=record j := by
  obtain ⟨n,hn⟩ := finite_test univ
  exact ⟨n,fun i j h => funext (fun m => hn i j (fun l _ => h l) m (mem_univ _))⟩

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
