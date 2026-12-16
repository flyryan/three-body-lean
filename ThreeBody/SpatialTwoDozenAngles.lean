module

public import ThreeBody.SpatialTwoDozenRows

/-! # Two extra coefficients separate the signs of the projection and angle -/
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

lemma determine (he : energy (u₀.row a (u₀.speed a T) z y₀)=
    energy (u₀.row b (u₀.speed b T) v x₀)) : a=b := by
  simp only [energy,row,speed] at he
  apply mul_left_cancel₀ u₀.cusp_pos.ne'
  linarith only [he]

lemma angle_unique (hne : M.m₂≠M.m₃)
    (hs : z^2=v^2) (hz : z^2<3/7)
    (he : (u₀.row a b z y₀).c12=(u₀.row a b v x₀).c12) : z=v := by
  have hh : 5*v^2-3≠0 := by linarith
  apply mul_left_cancel₀ hh
  apply mul_left_cancel₀ (u₀.skew_ne hne)
  apply mul_left_cancel₀ u₀.pull_pos.ne'
  apply mul_left_cancel₀ u₀.cusp_pos.ne'
  simp only [Data.c12,row,ContactSeries.second,ContactSeries.third,
    show z^3=z^2*z by ring,hs] at he
  linear_combination (66/5)*he

lemma projection_unique (hz : 0<z^2)
    (he : (u₀.row a b z y₀).c13=(u₀.row a b z x₀).c13) : y₀=x₀ := by
  have hh : z≠0 := by rintro rfl;norm_num at hz
  apply mul_left_cancel₀ hh
  apply mul_left_cancel₀ u₀.pull_pos.ne'
  apply mul_left_cancel₀ u₀.cusp_pos.ne'
  simp only [Data.c13,row] at he
  linear_combination (91/36)*he

lemma inject (he : 0<ε) (hne : M.m₂≠M.m₃) {k j : Signs}
    (h : u₀.Ready ε T k) (g : u₀.Ready ε T j)
    (h₀ : energy (u₀.datum ε T k)=energy (u₀.datum ε T j))
    (h₁ : (u₀.datum ε T k).c12=(u₀.datum ε T j).c12)
    (h₂ : (u₀.datum ε T k).c13=(u₀.datum ε T j).c13) : k=j := by
  rcases k with ⟨k,b,c⟩
  rcases j with ⟨j,d,f⟩
  have hk : k=j := u₀.bending he (u₀.determine h₀)
  subst j
  have hb : b=d := u₀.axis h.angle
    (u₀.angle_unique hne (h.square.trans g.square.symm)
      (h.square.trans_lt h.small.2) h₁)
  subst d
  have hc : c=f := u₀.side_unique h.large.side
    (u₀.projection_unique (h.square.symm ▸ h.angle) h₂)
  subst f
  rfl

end Units

end Many
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
