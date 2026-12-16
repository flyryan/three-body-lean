module

public import ThreeBody.SpatialLiftMasses

/-! # Realizing the collision geometry including zero angular momentum -/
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
variable {x y d A B w : E} {e ι : ℝ}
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

/-- Transverse speed divided by the spectator distance. -/
def lateral (i : Data) := √(i.V-i.p^2)

/-- If the transverse speed vanishes this component may be set to zero. -/
def projection (i : Data) := (i.y-i.p*i.z)/lateral i

def point (R : ℝ) : E := !₂[R,0,0]
def velocity (i : Data) (R : ℝ) : E := !₂[R*i.p,0,R*lateral i]
def ray (i : Data) : E := !₂[i.z,√(1-i.z^2-(projection i)^2),projection i]
def angular (i : Data) : E := !₂[0,-(i.I*lateral i),0]

lemma Possible.speed_sq (hi : Possible i) : lateral i^2=i.V-i.p^2 :=
  Real.sq_sqrt (sub_nonneg.mpr hi.speed)

lemma Possible.direction (hi : Possible i) :
    lateral i*projection i=i.y-i.p*i.z ∧ (projection i)^2 ≤ 1-i.z^2 := by
  have ht := hi.gram
  rw [←hi.speed_sq] at ht
  by_cases hs : lateral i=0
  · rw [hs] at ht
    have hz : i.y-i.p*i.z=0 := by nlinarith only [ht,sq_nonneg (i.y-i.p*i.z)]
    simp [projection,hs,hz,sub_nonneg.mpr hi.cosine]
  refine ⟨mul_div_cancel₀ _ hs,?_⟩
  rw [projection,div_pow,div_le_iff₀ (sq_pos_of_ne_zero hs)]
  exact ht

lemma Possible.unit (hi : Possible i) : ‖ray i‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [norm3,ray,Real.sq_sqrt (sub_nonneg.mpr hi.direction.2)]
  ring

lemma length (hr : 0<R) : ‖point R‖=R := by
  apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
  simp [norm3,point]

lemma Possible.magnitude (hi : Possible i) (R : ℝ) : ‖velocity i R‖^2=R^2*i.V := by
  simp [norm3,velocity,mul_pow,hi.speed_sq]
  ring

lemma angle (i : Data) (R : ℝ) : ⟪point R,ray i⟫=R*i.z := by simp [dot3,point,ray]

lemma projected (hi : Possible i) (R : ℝ) : ⟪velocity i R,ray i⟫=R*i.y := by
  simp [dot3,velocity,ray]
  linear_combination R*hi.direction.1

lemma radial (i : Data) (R : ℝ) : ⟪point R,velocity i R⟫=R^2*i.p := by
  simp [dot3,point,velocity]
  ring

open Burrau (moment)

lemma momentum (h : ScaleFor i M R ℓ) :
    outerMass M • moment (point R) (velocity i R)=angular i := by
  ext j
  fin_cases j <;> simp [moment,point,velocity,angular]
  linear_combination (lateral i)*h.weight

lemma Possible.angular_sq (hi : Possible i) : ‖angular i‖^2=spin i := by
  simp [angular,norm3,spin,mul_pow,hi.speed_sq]

lemma Possible.angular_ne (hi : Possible i) (hv : i.p^2 < i.V) : angular i≠0 := by
  intro h
  have he := hi.angular_sq
  rw [h,norm_zero,sq,zero_mul] at he
  exact (mul_pos (pow_pos hi.size 2) (sub_pos.mpr hv)).ne he

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
