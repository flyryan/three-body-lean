module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownRescale

/-! # Fixing the distance and sign at the contact -/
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
namespace ContactSeries
namespace Resolution

/-- A normalization for testing a fixed mass list. The outer radius
is the collision length scale and the radial velocity is nonnegative.
The two projected speeds and the free transverse speed remain unknown. -/
structure Standard (M : Masses) (ℓ : ℝ) (d₀ : Frame) : Prop extends Frame.Fits M d₀ where
  units : Lift.ScaleFor (d₀.atSign 1) M ℓ ℓ
  positive : 0≤d₀.p

lemma signed_square (r h : ℝ) (hr : 0<r) :
    ∃ b : ℝ, b≠0 ∧ b^2=r ∧ 0≤b^3*h := by
  have hu := Real.sqrt_pos.mpr hr
  have hs := Real.sq_sqrt hr.le
  rcases le_total 0 h with h|h
  · exact ⟨_,hu.ne',hs,mul_nonneg (pow_nonneg hu.le _) h⟩
  refine ⟨-√r,neg_ne_zero.mpr hu.ne',by rw [neg_sq,hs],?_⟩
  rw [show (-√r)^3= -(√r^3) by ring]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) h

theorem Admits.standard (h : Admits M n) (hℓ : 0<ℓ) (he : ℓ^3=9*gm M/2) :
    ∃ d₀ : Frame, Standard M ℓ d₀ ∧ d₀.Levels n := by
  obtain ⟨d₀,j,k⟩ := h
  obtain ⟨R,L,q⟩ := j.scale
  have hc : L=ℓ := by
    have hL := q.close
    have h₀ : L^3=ℓ^3 := q.cube.trans he.symm
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective h₀
  subst L
  obtain ⟨b,hb,hs,hp⟩ := signed_square (R/ℓ) d₀.p (div_pos q.far hℓ)
  refine ⟨_,⟨j.warped hb,?_,hp⟩,k.warped j.valid hb⟩
  rw [Frame.warp_read _ _ hb]
  have hu := rescale_units q hb
  rwa [hs,div_div_cancel₀ q.far.ne'] at hu

/-- The contrast and curvature depend only on the mass ratios. -/
def contrast (M : Masses) := left M-right M
def curvature (M : Masses) := 1+left M*right M/contrast M^2
def weight (M : Masses) := M.total/M.m₁
def offset (M : Masses) := 11*(weight M-1)

namespace Standard
variable {d₀ : Frame} (j₀ : Standard M ℓ d₀)
include j₀

lemma whole : d₀.G=weight M := by
  apply mul_right_cancel₀ j₀.valid.single.ne'
  change (d₀.atSign 1).g=weight M*(d₀.atSign 1).h
  rw [←j₀.units.full,←j₀.units.single,weight]
  have h₁ := M.h₁.ne'
  field_simp

lemma size : d₀.size=outerMass M*ℓ^2 := j₀.units.weight.symm

lemma shift : d₀.m*d₀.A/d₀.v=contrast M := by
  change (d₀.atSign 1).w=_
  rw [←j₀.units.shift,div_self j₀.units.far.ne',mul_one]
  rfl

lemma mix : (d₀.K-d₀.m^2)*d₀.A^2/d₀.v^2=left M*right M := by
  change (d₀.atSign 1).r=_
  rw [←j₀.units.mix,div_self j₀.units.far.ne',one_pow,mul_one]

end Standard

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
