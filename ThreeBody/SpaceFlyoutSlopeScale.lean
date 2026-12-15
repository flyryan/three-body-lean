module

public import ThreeBody.SpaceFlyoutShootEnergy
public import ThreeBody.SpaceFlyoutShootImage

/-! # Distance and speed scales for unrestricted masses -/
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
open Flyout (left right offset)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

/-- The inner gap is a and the outsider starts d + 2a from the
inner barycentre. The two velocity scales u and b are fixed by the
masses, gravity and a. The last three conditions only ask for d large. -/
structure Layout (M : Masses) where
  a : ℝ
  u : ℝ
  b : ℝ
  d : ℝ
  ha : 0 < a
  hu : 0 < u
  hb : 0 < b
  inner : a*u^2 = gm M
  outer : innerMass M*u^2 = 4*outerMass M*b^2
  far : 500*a ≤ d
  fast : Detection.gravity M / d ≤ b^2 / 1000
  weak : M.G*M.m₁*a/u / (b*d^2) ≤ 1/1000000

lemma binding_eq (M : Masses) : binding M = innerMass M * gm M := by
  have h := add_pos M.h₂ M.h₃
  unfold binding innerMass gm
  field_simp

namespace Layout

variable (A : Layout M)

def R := A.d+2*A.a
def budget := binding M / A.a
def pace (p : ℝ) := √(p^2 - 2*Detection.gravity M/A.d)
def margin := A.a*A.u/100

lemma hd : 0 < A.d := (mul_pos (by norm_num) A.ha).trans_le A.far

lemma radius : 500*A.a ≤ A.R := by unfold R;linarith only [A.ha,A.far]

lemma hR : 0 < A.R := (mul_pos (by norm_num) A.ha).trans_le A.radius

lemma surplus : 0 < A.budget := div_pos (binding_pos _) A.ha

lemma price : A.budget = innerMass M*A.u^2 := by
  rw [budget,binding_eq,←A.inner]
  have h := A.ha
  field_simp

lemma price' : A.budget = 4*outerMass M*A.b^2 := A.price.trans A.outer

lemma hmargin : 0 < A.margin := div_pos (mul_pos A.ha A.hu) (by norm_num)

lemma paid : outerMass M*(Detection.gravity M / A.d) ≤ A.budget/4000 := by
  rw [A.price']
  linarith only [mul_le_mul_of_nonneg_left A.fast (outer_pos M).le]

lemma small (hp : A.b ≤ p) : 2*Detection.gravity M/A.d < p^2 := by
  rw [mul_div_assoc]
  have hb := sq_pos_of_pos A.hb
  linarith only [A.fast,hb,pow_le_pow_left₀ A.hb.le hp 2]

lemma pace_sq (hp : A.b ≤ p) : A.pace p ^ 2 = p^2 - 2*Detection.gravity M/A.d :=
  Real.sq_sqrt (sub_nonneg.mpr (A.small hp).le)

lemma drift (hp : A.b ≤ p) : 9/10*p ≤ A.pace p := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_div_assoc]
  linarith only [A.fast,pow_le_pow_left₀ A.hb.le hp 2,sq_nonneg A.b]

lemma cover (hp : A.b ≤ p) : A.b/2 ≤ A.pace p := by
  linarith only [A.hb,hp,A.drift hp]

lemma positive (hp : A.b ≤ p) : 0 < A.pace p := (_root_.half_pos A.hb).trans_le (A.cover hp)

end Layout

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
