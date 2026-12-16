module

public import ThreeBody.SpaceFlyoutCoulombOrbitTrace

/-! # Pericentre dates and the fundamental period of a nonconstant radius -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
namespace RadiusLaw
variable (z₀ : RadiusLaw a ω δ θ q)
include z₀

lemma nearest (h : 0 < δ) (t : ℝ) :
    q t = a*(1-δ) ↔ ∃ m : ℤ, (m:ℝ)*(2*π) = ω*t+θ := by
  constructor
  · intro ht
    obtain ⟨u,hu,hq⟩ := z₀.solve t
    have hc : cos u = 1 := by
      have h₁ := mul_left_cancel₀ z₀.axis.ne' (hq.symm.trans ht)
      exact mul_left_cancel₀ h.ne' (by linarith only [h₁] : δ*cos u = δ*1)
    obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp hc
    have hs := Real.sin_add_int_mul_two_pi 0 m
    rw [zero_add,hm,sin_zero] at hs
    exact ⟨m,by rw [←hu,hs,mul_zero,sub_zero,hm]⟩
  rintro ⟨m,hm⟩
  have hc := (Real.cos_eq_one_iff _).mpr ⟨m,hm⟩
  have hs := Real.sin_add_int_mul_two_pi 0 m
  rw [zero_add,hm,sin_zero] at hs
  rw [z₀.exact_at (u:=ω*t+θ) (t:=t) (by rw [hs,mul_zero,sub_zero]),hc,mul_one]

lemma cycle : Function.Periodic q (2*π/ω) := by
  intro t
  obtain ⟨u,hu,hq⟩ := z₀.solve t
  have hv : u+2*π-δ*sin (u+2*π) = ω*(t+2*π/ω)+θ := by
    rw [mul_add,mul_div_cancel₀ _ z₀.motion.ne',Real.sin_add_two_pi]
    linarith only [hu]
  rw [z₀.exact_at hv,Real.cos_add_two_pi,hq]

lemma first : q (-θ/ω) = a*(1-δ) := by
  rw [z₀.exact_at (u:=0) (t:=-θ/ω)
    (by rw [mul_div_cancel₀ _ z₀.motion.ne',sin_zero];ring),cos_zero,mul_one]

lemma minimal (h : 0 < δ) (ht : 0 < T) (hp : Function.Periodic q T) : 2*π/ω ≤ T := by
  have he := (hp (-θ/ω)).trans z₀.first
  obtain ⟨m,hm⟩ := (z₀.nearest h _).mp he
  rw [mul_add,mul_div_cancel₀ _ z₀.motion.ne'] at hm
  have hv : 0 < (m:ℝ) := pos_of_mul_pos_left
    (show 0 < (m:ℝ)*(2*π) by linarith only [hm,mul_pos z₀.motion ht])
    (mul_pos two_pos pi_pos).le
  have hx : 1 ≤ (m:ℝ) := by
    have hm₀ : (0:ℤ) < m := by exact_mod_cast hv
    exact_mod_cast (show (1:ℤ) ≤ m by omega)
  apply (div_le_iff₀ z₀.motion).mpr
  linarith only [hm,mul_le_mul_of_nonneg_right hx (mul_pos two_pos pi_pos).le]

lemma axis_ecc {δ' ω' θ' : ℝ} (j : RadiusLaw b ω' δ' θ' q) :
    a = b ∧ δ = δ' := by
  have he := z₀.range_eq.symm.trans j.range_eq
  have hx := mul_le_mul_of_nonneg_left (show 1-δ ≤ 1+δ by linarith only [z₀.ecc.1]) z₀.axis.le
  have hy := mul_le_mul_of_nonneg_left (show 1-δ' ≤ 1+δ' by linarith only [j.ecc.1]) j.axis.le
  have hl := left_mem_Icc.mpr hx
  have hr := right_mem_Icc.mpr hx
  have hl' := left_mem_Icc.mpr hy
  have hr' := right_mem_Icc.mpr hy
  rw [he] at hl hr
  rw [←he] at hl' hr'
  have h₁ : a=b := by linarith only [hl.1,hr.2,hl'.1,hr'.2]
  subst b
  exact ⟨rfl,mul_left_cancel₀ z₀.axis.ne' (by linarith only [hl.1,hl'.1] : a*δ=a*δ')⟩

lemma parameters {δ' ω' θ' : ℝ} (h : 0 < δ) (j : RadiusLaw b ω' δ' θ' q) :
    a = b ∧ δ = δ' ∧ ω = ω' ∧ ∃ m : ℤ, (m:ℝ)*(2*π) = θ'-θ := by
  obtain ⟨rfl,rfl⟩ := z₀.axis_ecc j
  have he := le_antisymm (z₀.minimal h (div_pos (mul_pos two_pos pi_pos) j.motion) j.cycle)
    (j.minimal h (div_pos (mul_pos two_pos pi_pos) z₀.motion) z₀.cycle)
  have hh : ω = ω' := by
    have he' := (div_eq_div_iff z₀.motion.ne' j.motion.ne').mp he
    exact mul_left_cancel₀ (mul_pos two_pos pi_pos).ne' he'.symm
  subst ω'
  obtain ⟨m,hm⟩ := (j.nearest h _).mp z₀.first
  rw [mul_div_cancel₀ _ j.motion.ne'] at hm
  exact ⟨rfl,rfl,rfl,m,by linarith only [hm]⟩

end RadiusLaw

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
