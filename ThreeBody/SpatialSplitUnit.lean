module

public import ThreeBody.SpatialSplitTests

/-! # Fixing an arbitrary mass triple and choosing the collision geometry -/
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


/-- Normalize the outer distance at collision to one. -/
def atUnit (M : Masses) (ℓ z p y V a : ℝ) : Data :=
  ⟨outerMass M,innerMass M*ℓ^2,z,p,y,V,a,M.G*M.total,M.G*M.m₁,
    (left M-right M)*ℓ,left M*right M*ℓ^2⟩

theorem unit_scale (M : Masses) (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2)
    (z p y V a : ℝ) : ScaleFor (atUnit M ℓ z p y V a) M 1 ℓ := by
  constructor <;> simp [hl,hk,atUnit]

theorem unit_possible (M : Masses) (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2)
    (z p y V a : ℝ) (hz : z^2≤1) (hp : p^2≤V) (ht : (y-p*z)^2≤(1-z^2)*(V-p^2)) :
    Possible (atUnit M ℓ z p y V a) := by
  refine ⟨outer_pos M,mul_pos (inner_pos M) (pow_pos hl 2),mul_pos M.grav M.h₁,?_,?_,?_,hz,hp,ht⟩
  · exact mul_lt_mul_of_pos_left
      (show M.m₁<M.total by rw [Masses.total]; linarith only [M.h₂,M.h₃]) M.grav
  · have hh := actual_balance M hl (one_pos : (0:ℝ)<1)
    rw [Balanced,pressure_eq M hl one_pos] at hh
    simpa only [atUnit,constants,Constants.mix,div_one,one_pow,mul_one] using hh
  simpa only [atUnit,div_one,one_pow] using restriction M 1 hk

lemma unequal_shift (hd : M.m₂≠M.m₃) (hl : 0<ℓ) : (left M-right M)*ℓ ≠ 0 := by
  apply mul_ne_zero _ hl.ne'
  unfold left right
  rw [←sub_div]
  exact div_ne_zero (sub_ne_zero.mpr hd) (add_pos M.h₂ M.h₃).ne'

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
