module

public import ThreeBody.SpatialWeighedMinimum

/-! # Contact units for the twenty-four possible sign and pair choices -/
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

/-- Three free variables remain after choosing the size, a zero slope
and one candidate for the pair energy. We fix size one throughout. -/
structure Units (M : Masses) where
  far : ℝ
  near : ℝ
  large : 0<far
  small : 0<near
  size : outerMass M*far^2=1
  cube : near^3=9*gm M/2

theorem units (M : Masses) : Nonempty (Units M) := by
  obtain ⟨l,hl,hc⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  have hp := outer_pos M
  refine ⟨Real.sqrt (outerMass M)⁻¹,l,by positivity,hl,?_,hc⟩
  rw [Real.sq_sqrt (by positivity),mul_inv_cancel₀ hp.ne']

namespace Units
variable (u₀ : Units M)

def cusp := innerMass M*u₀.near^2
def pull := M.G*M.m₁/u₀.far^3
def gravity := M.G*M.total/u₀.far^3
def skew := (left M-right M)*(u₀.near/u₀.far)
def mix := left M*right M*(u₀.near/u₀.far)^2

lemma cusp_pos : 0<u₀.cusp := mul_pos (inner_pos M) (pow_pos u₀.small _)
lemma pull_pos : 0<u₀.pull := div_pos (mul_pos M.grav M.h₁) (pow_pos u₀.large _)
lemma apart : u₀.pull<u₀.gravity :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (show M.m₁<M.total by rw [Masses.total]; linarith only [M.h₂,M.h₃]) M.grav)
    (pow_pos u₀.large _)

lemma cube_cusp : u₀.cusp^3=Channel.signature M := by
  rw [cusp,mul_pow,show (u₀.near^2)^3=(u₀.near^3)^2 by ring,u₀.cube,
    Channel.signature]
  ring

lemma skew_ne (hne : M.m₂≠M.m₃) : u₀.skew≠0 := by
  refine mul_ne_zero (sub_ne_zero.mpr ?_) (div_pos u₀.small u₀.large).ne'
  rw [Flyout.left,Flyout.right,ne_eq,div_left_inj₀ (add_pos M.h₂ M.h₃).ne']
  exact hne

def row (a v z y : ℝ) : Data :=
  ⟨1,u₀.cusp,z,0,y,v,a,u₀.gravity,u₀.pull,u₀.skew,u₀.mix⟩

lemma scale (a v z y : ℝ) : ScaleFor (u₀.row a v z y) M u₀.far u₀.near :=
  ⟨u₀.large,u₀.small,u₀.size,rfl,rfl,rfl,u₀.cube,rfl,rfl⟩

lemma physical (hz : z^2≤1) (hv : 0≤v) (hy : y₀^2≤(1-z^2)*v) (a : ℝ) :
    Possible (u₀.row a v z y₀) := by
  have he := actual_balance M u₀.small u₀.large
  rw [Balanced,pressure_eq _ u₀.small u₀.large,u₀.size] at he
  refine ⟨one_pos,u₀.cusp_pos,u₀.pull_pos,u₀.apart,he,restriction M _ u₀.cube,hz,?_,?_⟩
  · simpa [row] using hv
  simpa [row] using hy

end Units

end Many
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
