module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownAllowance

/-! # Physical mass and length identities at a candidate. -/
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

namespace Locator

lemma mass_sum (M : Masses) : contrast M^2+4*(left M*right M)=1 := by
  have hb := add_pos M.h₂ M.h₃
  have h : left M+right M=1 := by
    rw [left,right,←add_div,div_self hb.ne']
  unfold contrast
  linear_combination (left M+right M+1)*h

lemma mass_ratio (M : Masses) :
    outerMass M * weight M * (left M*right M) = innerMass M := by
  have ha := M.h₁
  have hb := add_pos M.h₂ M.h₃
  have hc : 0<M.total := by unfold Masses.total; linarith only [ha,hb]
  unfold outerMass weight left right innerMass
  field_simp

variable {d₀ : Frame}

lemma physical_scale (j : d₀.Valid) (hw : d₀.G=weight M)
    (hz : d₀.skew=contrast M) (hm : d₀.mixing=left M*right M)
    (hi : d₀.size=outerMass M*ℓ^2)
    (hl : 0<ℓ) (hc : ℓ^3=9*gm M/2) : Lift.ScaleFor (d₀.atSign 1) M ℓ ℓ := by
  have hb := add_pos M.h₂ M.h₃
  have ha := M.h₁
  have he : d₀.whole-d₀.singleMass=2/9 := by
    have hx := j.mass_identity
    rw [hz,hm,mass_sum] at hx
    apply (sq_eq_sq₀ (sub_pos.mpr j.full).le (by norm_num : (0:ℝ)≤2/9)).mp
    linarith only [hx]
  have ht : d₀.singleMass*(weight M-1)=2/9 := by
    rw [Frame.whole,hw] at he
    linear_combination he
  have hs : M.G*M.m₁/ℓ^3=d₀.singleMass := by
    apply mul_right_cancel₀ (sub_pos.mpr (heavy M)).ne'
    rw [ht,hc,weight,Masses.total,gm]
    have hg := M.grav
    field_simp
    ring
  refine ⟨hl,hl,hi.symm,?_,?_,hs,hc,?_,?_⟩
  · change _=d₀.cusp
    rw [Frame.cusp,hi,hw,hm,←mass_ratio M]
    ring
  · change _=d₀.whole
    rw [Frame.whole,hw,←hs,weight]
    field_simp
  · rw [div_self hl.ne',mul_one]
    exact hz.symm
  rw [div_self hl.ne',one_pow,mul_one]
  exact hm.symm

end Locator

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
