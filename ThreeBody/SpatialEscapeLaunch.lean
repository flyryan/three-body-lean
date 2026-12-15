module

public import ThreeBody.SpatialEscapeComparison

/-! # The test in physical starting coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

def Launch (M : Masses) (L : ℝ) (P Z : Triple3) :=
  Test M (M.energyOf P Z) L (innerRadius P) (outerRadius M P) (Flyout.speed M P Z)

lemma Launch.certified (i : Launch M L Q V) (H : MaximalFlight M Q V D f) :
    Certificate M (M.energyOf Q V) L f 0 := by
  have hd : deriv (jacobi M f) 0 = Flyout.offset M V := (Flyout.offset_deriv M H.velocity).deriv
  rw [Certificate,radialSpeed,hd,rho,jacobi,H.position]
  exact i

theorem Launch.future (i : Launch M L Q V) (H : MaximalFlight M Q V D f) :
    ∃ v, v^2 = spare M L (outerRadius M Q) (Flyout.speed M Q V) ∧ Exit M D f 0 L v := by
  obtain ⟨v,hv,he⟩ := (i.certified H).exit (Ejection.journey H) H.flight.origin
  have hd : deriv (jacobi M f) 0 = Flyout.offset M V := (Flyout.offset_deriv M H.velocity).deriv
  rw [score,rho,radialSpeed,hd,jacobi,H.position] at hv
  exact ⟨v,hv,he⟩

theorem Launch.verified (i : Launch M L Q V) (h : Sundman.ordinary Q) :
    ∃ D f, MaximalFlight M Q V D f ∧ BoundedPair.Outcome D f ∧
      ∃ v, v^2 = spare M L (outerRadius M Q) (Flyout.speed M Q V) ∧ Exit M D f 0 L v := by
  obtain ⟨D,f,H⟩ := spatial M Q V h
  exact ⟨D,f,H,(i.certified H).outcome (Ejection.journey H) H.flight.origin,i.future H⟩

/-- With negative total energy, a fixed length based on just the inner
mass product eliminates the extra energy comparison. -/
theorem negative_test (he : e < 0) :
    let L := pairProduct M / (-e)
    0 < L ∧ (Test M e L r R u ↔ r < L ∧ heavy M * L < R ∧ 0 < u ∧ 0 < spare M L R u) := by
  dsimp only
  refine ⟨div_pos (pair_pos M) (neg_pos.mpr he),?_⟩
  refine ⟨fun i => ⟨i.inside,i.outside,i.out,i.fast⟩,?_⟩
  rintro ⟨hi,ho,hu,hv⟩
  refine ⟨hi,ho,hu,hv,?_⟩
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (pair_pos M).ne',add_neg_cancel]
  exact div_pos (mul_pos (outer_pos M) hv) two_pos

end Tidal.Endpoint

end ThreeBody.Space
