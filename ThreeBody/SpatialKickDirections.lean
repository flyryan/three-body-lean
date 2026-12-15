module

public import ThreeBody.SpatialKickMirror

/-! # A continuous family at exactly fixed energy and momenta -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Retune
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Trial Outcome)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
variable {M : Masses} {Q V P Z : Triple3} {x y u v w z a b d c : E}
  {p q t s r ε α β : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

/-- An affine line of directions for the reflecting plane. The radial
condition gives a nonzero projection as soon as the parameter changes. -/
structure Directions (M : Masses) (Q V : Triple3) where
  a : E
  b : E
  turns : moment (pair Q) a ≠ 0
  cancels : torque M (pair Q) (Flyout.offset M Q) a b = 0
  tangent : mixed M V a b = 0
  radial : 0 < ⟪Flyout.offset M Q,Flyout.offset M V⟫

theorem directions (M : Masses) (hx : pair Q ≠ 0)
    (hy : 0 < ⟪Flyout.offset M Q,Flyout.offset M V⟫) : Nonempty (Directions M Q V) := by
  have hn : Flyout.offset M Q ≠ 0 := by
    intro hh
    rw [hh,inner_zero_left] at hy
    exact lt_irrefl _ hy
  obtain ⟨a,b,hb,ha⟩ := available M hx hn
  let loadFactor := outerMass M * ⟪Flyout.offset M Q,Flyout.offset M V⟫
  have hl : 0 < loadFactor := mul_pos (outer_pos M) hy
  refine ⟨⟨a,b+(-mixed M V a b / loadFactor) • Flyout.offset M Q,ha,?_,?_,hy⟩⟩
  · rw [torque_shift,hb]
  rw [mixed_shift,div_mul_cancel₀ _ hl.ne',add_neg_cancel]

namespace Directions
variable (g : Directions M Q V)

def direction (t : ℝ) := g.b+t • Flyout.offset M Q
def scale (t : ℝ) := factor M V g.a (g.direction t)
def launch (t : ℝ) := mirror M V g.a (g.direction t)

lemma nonzero : g.a ≠ 0 := by
  intro h
  apply g.turns
  rw [h]
  simpa using (area_right (pair Q) (pair Q) 0)

theorem same (t : ℝ) : Same M Q V (g.launch t) := by
  apply mirror_same V g.nonzero
  rw [direction,torque_shift,g.cancels]

theorem original : g.launch 0 = V := by
  simp only [launch,direction,zero_smul,add_zero,mirror,factor,g.tangent,mul_zero,neg_zero,
    zero_div,shift_zero]

theorem continuous : Continuous g.launch :=
  (mirror_continuous M V g.nonzero).comp
    (show Continuous g.direction by unfold direction; fun_prop)

theorem crossed (h : spin Q V = 0) (ht : t ≠ 0) : spin Q (g.launch t) ≠ 0 := by
  apply mirror_move h g.turns
  rw [direction,mixed_shift,g.tangent,zero_add]
  exact mul_ne_zero ht (mul_pos (outer_pos M) g.radial).ne'

end Directions

end Tidal.Retune

end ThreeBody.Space
