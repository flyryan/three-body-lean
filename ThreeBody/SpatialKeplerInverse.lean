module

public import ThreeBody.SpatialKeplerMean

/-! # Kepler’s equation in coordinates valid even for a circle -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

namespace Ellipse
variable (l : Ellipse)

/-- The unique angle with the given mean anomaly. -/
def solve (s : ℝ) := Classical.choose (l.onto s)

lemma solved (s : ℝ) : l.mean (l.solve s) = s := Classical.choose_spec (l.onto s)

lemma solve_cont (s : ℝ) : ContinuousAt l.solve s := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε*l.lower,mul_pos hε l.floor_pos,fun {x} hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hd := l.inverse_bound (l.solve x) (l.solve s)
  rw [l.solved,l.solved] at hd
  exact hd.trans_lt ((div_lt_iff₀ l.floor_pos).mpr hx)

lemma solve_rate (s : ℝ) : HasDerivAt l.solve (l.factor (l.solve s))⁻¹ s :=
  (l.mean_rate _).of_local_left_inverse (l.solve_cont s) (l.positive _).ne'
    (Eventually.of_forall (fun _ => l.solved _))

lemma cycle (x : ℝ) :
    l.F (x+2*π) = l.F x ∧ l.H (x+2*π) = l.H x ∧
    l.rise (x+2*π) = l.rise x ∧ l.fall (x+2*π) = l.fall x := by
  simp only [F,H,rise,fall,turn,side,Real.sin_add_two_pi,Real.cos_add_two_pi,
    and_self]

lemma solve_cycle (s : ℝ) : l.solve (s+2*π) = l.solve s + 2*π := by
  apply l.strict.injective
  rw [l.solved,mean,(l.cycle _).2.2.1]
  have h := l.solved s
  unfold mean at h
  linarith only [h]

def angle (ν t : ℝ) := l.solve (ν*t)

lemma angle_rate (ν t : ℝ) :
    HasDerivAt (l.angle ν) (ν / l.factor (l.angle ν t)) t := by
  convert! (l.solve_rate (ν*t)).comp t ((hasDerivAt_id' t).const_mul ν) using 1
  rw [angle,div_eq_mul_inv]
  ring

lemma angle_cycle (hν : 0 < v) (t : ℝ) :
    l.angle v (t+2*π/v) = l.angle v t + 2*π := by
  rw [angle,angle,mul_add,mul_div_cancel₀ _ hν.ne',solve_cycle]

end Ellipse

end Tidal.Scattering

end ThreeBody.Space
