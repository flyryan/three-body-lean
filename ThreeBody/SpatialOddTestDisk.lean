module

public import ThreeBody.SpatialOddTestShape

/-! # A disk of asymmetric physical records with reversal along its boundary -/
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


namespace OddTest
open Mirror
variable {j : Data} {X : Trial t}


open Metric MvPolynomial
variable {z₀ : ℂ}

/-- The unit circle has equal partners. At the center the partners
are unequal. Every point in the larger ball breaks time reversal. -/
def family (z : ℂ) := shape (z.re/8) (z.im/8) ((1-‖z‖^2)/16)

lemma safe (hz : z₀∈ball 0 2) : Safe (z₀.re/8) (z₀.im/8) ((1-‖z₀‖^2)/16) := by
  rw [mem_ball_zero_iff] at hz
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    linarith [Complex.abs_re_le_norm z₀]
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    linarith [Complex.abs_im_le_norm z₀]
  · rw [abs_le]
    constructor <;> nlinarith [norm_nonneg z₀]
  rintro ⟨ha,hb,hc⟩
  have he : z₀=0 := Complex.ext (by rw [Complex.zero_re];linarith)
    (by rw [Complex.zero_im];linarith)
  rw [he] at hc
  norm_num at hc

lemma reflection_circle (hz : z₀∈sphere 0 1) : family (-z₀)=opposite (family z₀) := by
  rw [mem_sphere_zero_iff_norm] at hz
  simp [family,opposite,shape,hz,neg_div]

lemma coordinate (k : Fin 11) : Continuous (fun z => Formula.vector (family z) k) := by
  fin_cases k <;> simp [family,shape,Formula.vector,Matrix.cons_val] <;> fun_prop

lemma evaluation (P : Formula.Poly) (f : ℂ → Formula.Slot → ℝ)
    (hf : ∀ k, Continuous (fun x => f x k)) :
    Continuous (fun x => aeval (f x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul,aeval_X]
    exact hp.mul (hf n)

theorem reading (n : ℕ) : Continuous (fun z => record (family z) n) := by
  let f := fun z => Formula.instanceAt (family z) (family 0)
  have hf (k : Formula.Slot) : Continuous (fun z => f z k) := by
    rcases k with ⟨_|_,m⟩
    · exact coordinate m
    exact continuous_const
  have h := evaluation (Formula.difference n) f hf
  have he : (fun x => aeval (f x) (Formula.difference n)+record (family 0) n)=
      fun x => record (family x) n := by
    ext x
    rw [show f x=Formula.instanceAt (family x) (family 0) by rfl,
      Formula.evaluate,sub_add_cancel]
  rw [←he]
  exact h.add continuous_const

end OddTest
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
