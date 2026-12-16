module

public import ThreeBody.SpatialTwoDozenSigns

/-! # Two real sideways velocities for every sufficiently large sixth coefficient -/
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


namespace Many
open Weighed
variable {j : Data} {X Y : Trial t} {B H D₀ V₀ x₀ y₀ a₀ ε : ℝ}
variable {h₁ h₂ h₃ : Bool}

namespace Units
variable (u₀ : Units M)

def speed (a T : ℝ) := T+(u₀.gravity-u₀.cusp*a)
def cost (a z : ℝ) := (u₀.row a 0 z 0).c16
def factor := 657/5200*u₀.cusp*u₀.pull
def slope (z : ℝ) := (5*z^2-1)/2
def sideSq (a z T : ℝ) := slope z*u₀.speed a T-u₀.cost a z/u₀.factor
def side (a z T : ℝ) (b : Bool) := orient b (Real.sqrt (u₀.sideSq a z T))

lemma factor_pos : 0<u₀.factor :=
  mul_pos (mul_pos (by norm_num) u₀.cusp_pos) u₀.pull_pos

lemma identity (a v z y : ℝ) : (u₀.row a v z y).c16 =
    u₀.cost a z+u₀.factor*(y^2-slope z*v) := by
  simp only [cost,Data.c16,row,factor,slope]
  ring

lemma sixteenth (hy : y₀^2=u₀.sideSq a z T) :
    (u₀.row a (u₀.speed a T) z y₀).c16=0 := by
  rw [identity,hy,sideSq]
  have hp := u₀.factor_pos.ne'
  field_simp
  ring

structure InteriorSpeed (u₀ : Units M) (a z T : ℝ) : Prop where
  speed : 0<u₀.speed a T
  energy : 0<5*u₀.cusp*a/9+u₀.speed a T/2-u₀.gravity
  side : 0<u₀.sideSq a z T
  gram : u₀.sideSq a z T<(1-z^2)*u₀.speed a T

lemma late (a : ℝ) (hz : Interior (z^2)) :
    ∀ᶠ T in atTop, InteriorSpeed u₀ a z T := by
  have ha : 0<slope z := by rw [slope]; linarith only [hz.1]
  have hb : 0<1-z^2-slope z := by rw [slope]; linarith only [hz.2]
  have hv : Tendsto (u₀.speed a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [hv.eventually (eventually_gt_atTop 0),
    hv.eventually (eventually_gt_atTop (2*u₀.gravity-10*u₀.cusp*a/9)),
    hv.eventually (eventually_gt_atTop ((u₀.cost a z/u₀.factor)/slope z)),
    hv.eventually (eventually_gt_atTop (-(u₀.cost a z/u₀.factor)/(1-z^2-slope z)))]
    with T ht he hr hg
  refine ⟨ht,by linarith only [he],?_,?_⟩
  · rw [sideSq]
    linarith only [(div_lt_iff₀ ha).mp hr]
  rw [sideSq]
  linarith only [(div_lt_iff₀ hb).mp hg]

lemma side_sq (hp : 0<u₀.sideSq a z T) (h : Bool) :
    u₀.side a z T h ^2=u₀.sideSq a z T := by
  rw [side,square,Real.sq_sqrt hp.le]

lemma side_unique (hp : 0<u₀.sideSq a z T) (he : u₀.side a z T h₁=u₀.side a z T h₂) :
    h₁=h₂ := sign_unique (Real.sqrt_pos.mpr hp).ne' he

end Units

end Many
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
