module

public import ThreeBody.SpaceFlyoutSlopeMomentScale

/-! # Fixing the total spin magnitude without leaving the shooting constraints -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Inclined
open BoundedPair (binding binding_pos)
open Flyout (left right)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

namespace Layout

variable (A : Layout M)

lemma root_bounds (hj : 0 < j) (hx : |innerMass M*ξ.im| ≤ j/100) :
    0 ≤ j^2 - (4/5*innerMass M*ξ.im)^2 ∧
    0 < tiltComponent (M:=M) j ξ ∧ tiltComponent (M:=M) j ξ ≤ 3/2*j := by
  have hh : |4/5*innerMass M*ξ.im| ≤ j/2 := by
    rw [mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4/5)]
    linarith only [hj,hx]
  have he : (j/2)^2 ≤ j^2 - (4/5*innerMass M*ξ.im)^2 := by
    linarith only [sq_nonneg j, sq_le_sq.mpr (hh.trans (le_abs_self _))]
  have hl := Real.le_sqrt_of_sq_le he
  have hr : √(j^2 - (4/5*innerMass M*ξ.im)^2) ≤ j :=
    Real.sqrt_le_iff.mpr ⟨hj.le,sub_le_self _ (sq_nonneg _)⟩
  refine ⟨(sq_nonneg _).trans he,?_⟩
  unfold tiltComponent
  constructor <;> linarith only [hj,hl,hr,(abs_le.mp hx).1,(abs_le.mp hx).2]

lemma rotate_bias (hj : 0 < j) (hh : innerMass M*A.margin ≤ j/100)
    (hr : A.Room (2*j)) (hz : A.zone ξ) : A.Bias (A.rotate j ξ) := by
  obtain ⟨ha,hb⟩ := A.coordinate hh hz
  obtain ⟨_,hp,hl⟩ := root_bounds hj hb
  apply A.steer_bias
  rw [abs_neg,abs_of_pos hp]
  change |2*j| + _ ≤ A.lever * (A.b/100) at hr
  rw [abs_of_pos (by positivity : 0 < 2*j)] at hr
  linarith only [hr,hj,ha,hl,mul_pos (inner_pos M) A.hmargin]

lemma rotate_volume (hj : 0 < j) (hh : innerMass M*A.margin ≤ j/100)
    (hz : A.zone ξ) (p : ℝ) : 0 < volume M A.points (A.launch p (A.rotate j ξ) ξ) := by
  have hp := (root_bounds hj (A.coordinate hh hz).2).2.1
  have ha := A.ha
  have hr := A.hR
  have hl := A.lever_pos
  rw [rotate,A.steer_volume]
  positivity

lemma rotate_norm (hj : 0 < j) (hh : innerMass M*A.margin ≤ j/100)
    (hz : A.zone ξ) (p : ℝ) : ‖total M A.points (A.launch p (A.rotate j ξ) ξ)‖ = j := by
  have hp := (root_bounds hj (A.coordinate hh hz).2).1
  apply (sq_eq_sq₀ (norm_nonneg _) hj.le).mp
  rw [rotate,A.total_eq,frame_norm,tiltComponent]
  linarith only [Real.sq_sqrt hp]

theorem controlled (he : -(A.budget/2) ≤ e) (hj : 0 < j) (hr : A.Room (2*j))
    (hh : innerMass M*A.margin ≤ j/100) :
    ∃ p ξ D f, Shot A p (A.rotate j ξ) ξ D f ∧
      M.energyOf A.points (A.launch p (A.rotate j ξ) ξ) = e ∧
      ‖total M A.points (A.launch p (A.rotate j ξ) ξ)‖ = j ∧
      0 < volume M A.points (A.launch p (A.rotate j ξ) ξ) := by
  obtain ⟨p,ξ,D,f,g,h⟩ := A.tuned he (A.rotate_cont j)
    (fun _ hz => A.rotate_bias hj hh hr hz)
  exact ⟨_,_,_,_,g,h,A.rotate_norm hj hh g.small _,A.rotate_volume hj hh g.small _⟩

end Layout

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
