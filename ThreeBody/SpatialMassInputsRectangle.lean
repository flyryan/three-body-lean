module

public import ThreeBody.SpatialMassInputsShape

/-! # The exact rectangular family in physical input ratios -/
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


namespace Prescribed
open Resolution Resolution.Locator

open ThreeBody.Space.RootSigns.Classify (order level level_ok order_ok)

/-- The two parameters have elementary definitions in terms of the
masses. No ratio of individual masses has to be rational. -/
def Box (q z : ℝ) : Prop :=
  q∈Icc (275/4) (220/3) ∧ z∈Icc (1/31) (5/153)

lemma in_box {q z : ℝ} (h : Box q z) (hq : ratio M=q) (hz : splitSq M=z) :
    Middle M := by
  have hp : 0<z := by linarith only [h.2.1]
  have ht : 0<q := by linarith only [h.1.1]
  constructor
  · rw [curvature_eq,hz,mem_Icc,←sub_le_iff_le_add',←le_sub_iff_add_le',
      le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> linarith only [h.2.1,h.2.2]
  rw [offset_eq,hq,mem_Icc,le_div_iff₀ ht,div_le_iff₀ ht]
  constructor <;> linarith only [h.1.1,h.1.2]

theorem rectangle (h : Box (ratio (heaviest M)) (splitSq (heaviest M))) (n : ℕ) :
    Suffices M n ↔ 18≤n :=
  (reorder M n).symm.trans ((in_box h rfl rfl).iff n)

/-- Build a mass list for any physically valid pair of ratios, including
a split whose individual fractions are irrational. -/
theorem realize {q z : ℝ} (hz : 0≤z) (hu : z<1)
    (hq : (1+Real.sqrt z)/2≤q) (hg : 0<G) :
    ∃ M : Masses, M.G=G ∧ M.m₁=q ∧ M.m₂=(1+Real.sqrt z)/2 ∧
      M.m₃=(1-Real.sqrt z)/2 ∧ heaviest M=M ∧ ratio M=q ∧ splitSq M=z := by
  have hs := Real.sqrt_nonneg z
  have he := Real.sq_sqrt hz
  have hw : Real.sqrt z<1 := by nlinarith only [he,hu]
  let M : Masses := ⟨q,(1+Real.sqrt z)/2,(1-Real.sqrt z)/2,G,
    by linarith,by linarith,by linarith,hg⟩
  have h₁ : M.m₂≤M.m₁ ∧ M.m₃≤M.m₁ :=
    ⟨hq,show (1-Real.sqrt z)/2≤q by linarith⟩
  have h₂ : M.m₂+M.m₃=1 := by dsimp [M];ring
  refine ⟨M,rfl,rfl,rfl,rfl,by rw [heaviest,ite_eq_left h₁],?_,?_⟩
  · rw [ratio,h₂,div_one]
  rw [splitSq,Flyout.left,Flyout.right,h₂,div_one,div_one]
  have h₃ : M.m₂-M.m₃=Real.sqrt z := by dsimp [M];ring
  rw [h₃,he]

end Prescribed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
