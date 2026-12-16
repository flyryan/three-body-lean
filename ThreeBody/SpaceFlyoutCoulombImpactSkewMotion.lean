module

public import ThreeBody.SpaceFlyoutCoulombImpactFifteen

/-! # Reading a perpendicular velocity or distinguishing the two nodal signs -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole

def oddSlope (x y d : E) :=
  H3 ⟪x,d⟫ (‖x‖^2) ⟪y,d⟫ ⟪x,y⟫

lemma oddSlope_neg (x y d : E) : oddSlope x y (-d) = -oddSlope x y d := by
  rw [oddSlope,oddSlope,inner_neg_right,inner_neg_right,H3,H3]
  ring

lemma oddSlope_transpose (h : Gram x y d A B w) : oddSlope x y d = oddSlope A B w := by
  rcases h with ⟨rfl',_,_,hxy,hxd,hyd⟩
  rw [oddSlope,oddSlope,hxd,hyd,hxy,rfl']

lemma Jet.slope_iff (h : Jet 13 (inertiaAt M f) τ (inertiaAt M f') τ)
    (a : RecordAt (inertiaAt M f) τ) (b : RecordAt (inertiaAt M f') τ)
    (j : Sight M e D f τ d) (k : Sight M e D' f' τ w) :
    Jet 15 (inertiaAt M f) τ (inertiaAt M f') τ ↔
      M.m₂=M.m₃ ∨ oddSlope (jacobi M f τ) (deriv (jacobi M f) τ) d =
        oddSlope (jacobi M f' τ) (deriv (jacobi M f') τ) w := by
  rw [h.fixed_fifteen a b j k,directionalSkew,directionalSkew,reach,reach,
    ←((h.nine a b j.toSite k.toSite).eight.seven.fixed j k).1.nx,
    div_left_inj₀ (pow_pos j.radius_pos 7).ne']
  by_cases he : M.m₂=M.m₃
  · have hz : A3 M=0 := by simp [A3,left,right,he]
    simp only [hz,zero_mul,he,true_or]
  rw [mul_right_inj' (a3_nz he),or_iff_right he]
  simp only [oddSlope,swell,((h.nine a b j.toSite k.toSite).eight.seven.fixed j k).1.nx]

lemma Nine.perpendicular (h : Nine (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w)
    (hz : ⟪jacobi M f s,d⟫=0)
    (hs : oddSlope (jacobi M f s) (deriv (jacobi M f) s) d =
      oddSlope (jacobi M f' t) (deriv (jacobi M f') t) w) :
    Picture M f f' s t d w := by
  have hg := (h.eight.seven.fixed j k).1
  have hn : ⟪jacobi M f' t,w⟫=0 := by nlinarith [h.eight.seven.projection_sq j k]
  refine ⟨hg.nx,hg.ny,j.unit.trans k.unit.symm,hg.xy,hz.trans hn.symm,?_⟩
  have hr := j.radius_pos
  rw [oddSlope,oddSlope,hz,hn,←hg.nx] at hs
  simp only [H3,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_sub,zero_mul,sub_zero] at hs
  exact mul_left_cancel₀ (neg_ne_zero.mpr (by positivity))
    ((div_left_inj₀ (by norm_num : (2:ℝ)≠0)).mp hs)

end Impact

end Tidal.LongRange

end ThreeBody.Space
