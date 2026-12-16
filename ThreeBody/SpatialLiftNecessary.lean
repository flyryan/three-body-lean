module

public import ThreeBody.SpatialLiftGram

/-! # All isolated binary collisions pass the same polynomial tests -/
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
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)

lemma restriction (M : Masses) (R : ℝ)
    (hc : ℓ^3=9*gm M/2) :
    4*(((left M-right M)*(ℓ/R))^2+4*(left M*right M*(ℓ/R)^2))^3=
      81*(M.G*M.total/R^3-M.G*M.m₁/R^3)^2 := by
  have ha : ((left M-right M)*(ℓ/R))^2+4*(left M*right M*(ℓ/R)^2)=(ℓ/R)^2 := by
    rw [show ((left M-right M)*(ℓ/R))^2+4*(left M*right M*(ℓ/R)^2)=
      (left M+right M)^2*(ℓ/R)^2 by ring,Flyout.split,one_pow,one_mul]
  have he : M.G*M.total/R^3-M.G*M.m₁/R^3=gm M/R^3 := by
    rw [gm,Masses.total]; ring
  rw [ha,he,div_pow,div_pow,show (ℓ^2)^3=(ℓ^3)^2 by ring,hc]
  ring

theorem snapshot_possible (M : Masses) (H : ℝ) (y : E)
    (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) (hx : 0 < ‖x‖) (hd : ‖d‖=1) :
    Possible (snapshot M ℓ H x y d) := by
  have he := actual_balance M hl hx
  rw [Balanced,pressure_eq _ hl hx] at he
  obtain ⟨ha,hb,hc⟩ := space_gram hx hd y
  refine ⟨mul_pos (outer_pos M) (pow_pos hx _),mul_pos (inner_pos M) (pow_pos hl _),
    div_pos (mul_pos M.grav M.h₁) (pow_pos hx _),?_,he,restriction M ‖x‖ hk,ha,hb,hc⟩
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (show M.m₁<M.total by rw [Masses.total]; linarith only [M.h₂,M.h₃]) M.grav) (pow_pos hx _)

namespace ScaleFor
variable (b₀ : ScaleFor i M R ℓ)
include b₀

lemma pair : i.g-i.h=gm M/R^3 := by
  rw [←b₀.full,←b₀.single,gm,Masses.total]
  ring

lemma ratio : i.h*(1+ratioOf M)=i.g := by
  rw [←b₀.single,←b₀.full,←mass_ratio]
  ring

lemma total_strength : marker M=i.I^3*i.g^2 := by
  rw [←b₀.full,←b₀.weight,large_eq,polarity]
  change outerMass M*(outerMass M*(M.G*M.total))^2=_
  have h := b₀.far
  field_simp

end ScaleFor

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
