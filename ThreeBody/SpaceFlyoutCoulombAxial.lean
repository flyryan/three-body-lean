module

public import ThreeBody.SpaceFlyoutCoulombTests

/-! # Parallel terminal displacement forces collinearity -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open RadialPhase (lenz reaction response Leg Close instant)
open Scattering (Decay Tracks)
open Flyout (left right)
open Average (secant)
variable {l : Filter ℝ} {k : ℝ}

open Asymptotics
variable {p q m : ℝ → ℝ} {F H : ℝ → E}

variable (g : Frame M f)

def across (d : E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := moment d
      map_add' := moment_add d
      map_smul' := fun c y => Average.area_right d y c }

lemma moment_self (d : E) : moment d d = 0 := by
  ext i
  fin_cases i <;> simp [moment] <;> ring

lemma lever_add (x y d : E) (r : ℝ) :
    moment x y = moment (x-r • d) y + r • moment d y := by
  ext i
  fin_cases i <;> simp [moment] <;> ring

lemma Frame.axial_lever : lever g =O[atTop] (defect g (across g.d)) := by
  have hh := bound_moment (g.sideways_control (across g.d)) (bounded_tendsto g.travels)
  simp only [mul_one] at hh
  have hp := bound_shrink (bound_shrink (g.y_control (across g.d)) g.reciprocal)
    (bounded_decay g.distances)
  refine (hh.add hp).congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  rw [lever,lever_add (pair (f t)) _ g.d (lengthAt f t),Average.area_right g.d]
  rfl

lemma Frame.axial_spin : TorqueControl g (across g.d) := by
  apply g.torque_test
  simpa only [smul_eq_mul,mul_comm (lengthAt f _)] using g.signal_length.smul g.axial_lever

lemma Frame.axial_force : ExteriorControl g (across g.d) := by
  apply g.exterior_test
  have hl := ((across g.d).isBigO_comp (sideways g) atTop).trans
    (g.sideways_control (across g.d))
  refine (bound_shrink hl (bounded_tendsto g.weights.2)).congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  rw [sideways,map_sub,map_smul,show across g.d g.d = 0 from moment_self _,smul_zero,sub_zero]
  rfl

theorem Frame.parallel_line (hw : moment g.d g.W = 0) (hb : moment g.d g.B = 0) :
    ∀ᶠ t in atTop, pair (f t) = lengthAt f t • g.d ∧ moment g.d (jacobi M f t) = 0 :=
  g.rigid (across g.d) hw hb g.axial_spin g.axial_force

end Tidal.LongRange

end ThreeBody.Space
