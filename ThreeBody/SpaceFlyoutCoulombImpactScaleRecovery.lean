module

public import ThreeBody.SpaceFlyoutCoulombImpactMassRatio

/-! # Recovering mass parameters from the external marker, impulse and mass ratio -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}


def ScaleMatch (M N : Masses) (r : ℝ) := N.m₁=r*M.m₁ ∧
  ((N.m₂=r*M.m₂ ∧ N.m₃=r*M.m₃) ∨ (N.m₂=r*M.m₃ ∧ N.m₃=r*M.m₂))

lemma same_scale : ScaleMatch M N 1 ↔ Echo.SamePair M N := by
  simp only [ScaleMatch,Echo.SamePair,one_mul]
  constructor
  · rintro ⟨h,⟨hb,hc⟩|⟨hb,hc⟩⟩
    · exact ⟨h.symm,Or.inl ⟨hb.symm,hc.symm⟩⟩
    exact ⟨h.symm,Or.inr ⟨hc.symm,hb.symm⟩⟩
  rintro ⟨h,⟨hb,hc⟩|⟨hb,hc⟩⟩
  · exact ⟨h.symm,Or.inl ⟨hb.symm,hc.symm⟩⟩
  exact ⟨h.symm,Or.inr ⟨hc.symm,hb.symm⟩⟩

lemma first_known (hr : compatible M.G N.G r) (he : marker M=marker N)
    (hh : ratioOf M=ratioOf N) : N.m₁=r*M.m₁ := by
  have ht := ratio_pos N
  rw [marker_ratio,marker_ratio,hh,mul_left_inj'
    (by positivity : ratioOf N^3/(1+ratioOf N)≠0),←hr.2,mul_assoc,
    ←mul_pow,mul_right_inj' (sq_pos_of_pos N.grav).ne'] at he
  exact (pow_left_inj₀ N.h₁.le (mul_pos hr.1 M.h₁).le (by decide : (5:ℕ)≠0)).mp he.symm

lemma from_sum (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<h) (hv : 0<v)
    (hs : a+b=c+h) (hi : code v a b=code v c h) :
    (a=c ∧ b=h) ∨ (a=h ∧ b=c) := by
  rw [code, code, mul_right_inj' (by positivity : (2:ℝ)/9*v^2≠0),blend,blend,hs,
    div_left_inj₀ (add_pos hc hd).ne'] at hi
  have hp := (pow_left_inj₀ (mul_pos ha hb).le (mul_pos hc hd).le
    (by decide : (3:ℕ)≠0)).mp hi
  have he : (a-c)*(a-h)=0 := by linarith only [hp,congrArg (fun q => a*q) hs]
  rcases mul_eq_zero.mp he with h|h
  · left; constructor <;> linarith only [hs,h]
  right; constructor <;> linarith only [hs,h]

lemma signature_code (M : Masses) : signature M=code M.G M.m₂ M.m₃ := by
  rw [sig_eq,code,blend]
  ring

theorem recover_mass_ratio (hr : compatible M.G N.G r) (he : marker M=marker N)
    (hi : signature M=signature N) (hh : ratioOf M=ratioOf N) : ScaleMatch M N r := by
  have ha := first_known hr he hh
  refine ⟨ha,from_sum N.h₂ N.h₃ (mul_pos hr.1 M.h₂) (mul_pos hr.1 M.h₃) N.grav ?_ ?_⟩
  · rw [ratioOf,ratioOf,ha] at hh
    have hv := (div_eq_div_iff M.h₁.ne' (mul_pos hr.1 M.h₁).ne').mp hh
    apply mul_right_cancel₀ M.h₁.ne'
    linarith only [hv]
  rw [hr.code_eq,←signature_code,←signature_code,hi]

end Impact

end Tidal.LongRange

end ThreeBody.Space
