module

public import ThreeBody.SpatialSweepRigidity

/-! # From the contact geometry to the three moment tests -/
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
variable {l v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Sweep
open BoundedPair (binding_pos)
open Flyout (inner_pos left_pos right_pos)

/-- The direction rate uses the velocity of the spectator relative to
the pair's center of mass. The reference ray stays fixed. -/
def angular (x y d : E) :=
  ⟪y,d⟫/‖x‖ - (⟪x,y⟫/‖x‖^2)*(⟪x,d⟫/‖x‖)

def cell (M : Masses) (y d : E) (hx : 0 < ‖x‖) : Cell where
  A := M.G*M.m₁/‖x‖^3
  B := binding M^3*A3 M/‖x‖^4
  C := binding M^4*A4 M/‖x‖^5
  z := ⟪x,d⟫/‖x‖
  v := angular x y d
  ha := div_pos (mul_pos M.grav M.h₁) (pow_pos hx _)
  hc := div_pos (mul_pos (pow_pos (binding_pos M) _)
    (mul_pos (mul_pos (mul_pos M.grav M.h₁) (inner_pos M))
      (add_pos (pow_pos (left_pos M) _) (pow_pos (right_pos M) _)))) (pow_pos hx _)

variable (M : Masses) (y d : E) (hx : 0 < ‖x‖)

lemma balanced (h : (cell M y d hx).B=0) : M.m₂=M.m₃ := by
  have hn := (pow_pos (binding_pos M) 3).ne'
  have hp := (mul_pos (mul_pos M.grav M.h₁) (inner_pos M)).ne'
  change binding M^3*A3 M/‖x‖^4=0 at h
  rw [div_eq_zero_iff,mul_eq_zero,A3,mul_eq_zero] at h
  have hh : left M=right M := sub_eq_zero.mp (((h.resolve_right
    (pow_pos hx 4).ne').resolve_left hn).resolve_left hp)
  exact (Tidal.LongRange.imbalance M).mp hh

lemma second (hd : ‖d‖=1) : (cell M y d hx).second=tide M x d := by
  rw [tide_eq hx hd]
  simp only [Cell.second,cell,div_pow,mul_div_assoc]

lemma turn :
    6*(cell M y d hx).turn=tideRate M x y d+3*(⟪x,y⟫/‖x‖^2)*(cell M y d hx).second := by
  simp only [Cell.turn,Cell.second,cell,angular,tideRate]
  field_simp
  ring

lemma third : (cell M y d hx).third=2*coreWeight M*(binding M*octupole M x d) := by
  simp only [Cell.third,cell,A3,A2,coreWeight,octupole,oddPart]
  field_simp

lemma skew :
    3*(cell M y d hx).skew =
      2*Fork.rotatedSkew M x y d-3*(⟪x,y⟫/‖x‖^2)*(cell M y d hx).third := by
  simp only [Cell.skew,Cell.third,cell,angular,Fork.rotatedSkew,oddSlope,H3]
  field_simp
  ring

lemma fourth : (cell M y d hx).fourth=8*quartic M x d := by
  simp only [Cell.fourth,cell,quartic,L4]
  field_simp

lemma rate :
    20*(cell M y d hx).rate =
      8*quarticRate M x y d+5*(⟪x,y⟫/‖x‖^2)*(cell M y d hx).fourth := by
  simp only [Cell.rate,Cell.fourth,cell,angular,quarticRate,ContactSeries.shift₄,L4]
  field_simp
  ring

end Sweep

end ThreeBody.Space.Tidal.LongRange.Impact
