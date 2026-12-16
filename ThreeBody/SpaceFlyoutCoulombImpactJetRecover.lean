module

public import ThreeBody.SpaceFlyoutCoulombImpactJetCascade

/-! # The normalized signal distinguishes all nine coefficients -/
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
namespace Compare
variable {A B : Imprint} {r₁ r₂ v₁ v₂ : ℝ}
lemma differential (he : A.residue=B.residue) (r b s t u : ℝ) (p q : ℝ → ℝ) :
    let X := signal A p s u
    let Y := signal B q t u
    let m := slope A u X Y
    (sample p s u-sample q t u)*m =
      (A.finite-B.finite)*u^2*m + ((A.even-B.even)*u^4*Y^2 +
      ((A.odd-B.odd)*u^5*m + ((A.stretch-B.stretch)*u^6*Y +
      ((r-b)*u^8*(1:ℝ) + (normalized A r p s u-normalized B b q t u))))) := by
  dsimp only
  have h := slope_equation he r b u (signal A p s u) (signal B q t u)
  unfold normalized
  have he' : sample p s u-sample q t u =
      signal A p s u-signal B q t u+(A.finite-B.finite)*u^2+(A.odd-B.odd)*u^5 := by
    unfold signal
    ring
  rw [he']
  linear_combination h

lemma recover (h : Inclination A r₁ v₁ p s) (k : Inclination B r₂ v₂ q t)
    (he : A.residue=B.residue) (he' : a^3=A.residue) (ha : a≠0)
    (hs : Lead 9 (fun u => sample p s u-sample q t u) 0) :
    A.finite=B.finite ∧ A.even=B.even ∧ A.odd=B.odd ∧ A.stretch=B.stretch ∧
      r₁=r₂ ∧ v₁=v₂ := by
  have hp := limit_from_cube (a:=a) (he'.symm ▸ (sample_cube p s).mp h.2.2.residue)
  have hq := limit_from_cube (a:=a) ((he'.trans he).symm ▸ (sample_cube q t).mp k.2.2.residue)
  have hm := slope_limit (signal_limit A hp) (signal_limit B hq) ha he'
  have ht := hs.weight hm
  rw [zero_mul] at ht
  have hi := ht.congr (Eventually.of_forall (fun u => differential he r₁ r₂ s t u p q))
  have hh := cascade hm (mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
    (signal_limit B hq) ha
    ((residual_limit h ha hp).sub (residual_limit k ha hq)) hi
  simp only [sub_eq_zero] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,
    mul_right_cancel₀ ha hh.2.2.2.2.2⟩

theorem same (h : Inclination A r₁ v₁ p s) (k : Inclination A r₁ v₂ q t)
    (he : a^3=A.residue) (ha : a≠0) :
    Lead 9 (fun u => sample p s u-sample q t u) ((v₁*a-v₂*a)/(3*a^3)) := by
  have hp := limit_from_cube (a:=a) (he.symm ▸ (sample_cube p s).mp h.2.2.residue)
  have hq := limit_from_cube (a:=a) (he.symm ▸ (sample_cube q t).mp k.2.2.residue)
  have hm := slope_limit (signal_limit A hp) (signal_limit A hq) ha he
  have hn : 3*a^3≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  apply (((residual_limit h ha hp).sub (residual_limit k ha hq)).divided hm hn).congr
  filter_upwards [hm.eventually_ne hn] with u hu
  have h₀ := differential (A:=A) rfl r₁ r₁ s t u p q
  simp only [sub_self,zero_mul,zero_add] at h₀
  exact (div_eq_iff hu).mpr h₀.symm

end Compare

end Impact

end Tidal.LongRange

end ThreeBody.Space
