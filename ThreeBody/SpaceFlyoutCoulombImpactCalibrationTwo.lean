module

public import ThreeBody.SpaceFlyoutCoulombImpactRatio

/-! # Mass calibration from one odd coefficient and two strengths -/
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
lemma slots_order (h₁ : Slot M η ω a) (h₂ : Slot M β μ b) (hne : η ≠ β) :
    ∃ c, Ordered M a b c := by
  obtain ⟨N,hN,rfl,rfl,rfl⟩ := h₁
  obtain ⟨N₁,hN₁,rfl,rfl,rfl⟩ := h₂
  rcases hN.relative hN₁ with rfl|rfl|rfl
  · exact (hne rfl).elim
  · exact ⟨_,N,hN,rfl,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,N,hN,rfl,Or.inr ⟨rfl,rfl⟩⟩

lemma recover_ratio (hG : 0 < h) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2/9*((h*(a+b+c))^2*(a*(b+c)/(a+b+c))^3)/code h c a=ratio (a/c) (b/c) := by
  rw [code,blend,ratio]
  field_simp
  ring

structure TwoMass (h η β ω a b c : ℝ) : Prop where
  pa : 0 < a
  pb : 0 < b
  pc : 0 < c
  A : η=code h b c
  B : β=code h c a
  quotient : 2/9*ω^2/β=ratio (a/c) (b/c)

lemma calibrate (k : Ordered M a b c) (h₁ : Slot M η ω a) (h₂ : Slot M β μ b) :
    TwoMass M.G η β ω a b c := by
  obtain ⟨he,hw⟩ := h₁.same k.encode
  have hb := (h₂.same k.rot.encode).1
  have hz := M.grav
  have ha := k.first_pos
  have hq := k.rot.first_pos
  have hc := k.rot.rot.first_pos
  refine ⟨ha,hq,hc,he,hb,?_⟩
  rw [hb,hw,k.total,Real.sq_sqrt (by positivity)]
  exact recover_ratio hz ha hq hc

theorem TwoMass.unique (hg : 0 < h) (j : TwoMass h η β ω a b c)
    (k : TwoMass h η β ω a₀ c₀ c₁) : a=a₀ ∧ b=c₀ ∧ c=c₁ := by
  have he := uncode hg (j.B.symm.trans k.B)
  rw [blend_swap,blend_swap c₁ a₀] at he
  exact two_inverse j.pa j.pb j.pc k.pa k.pb k.pc
    (uncode hg (j.A.symm.trans k.A)) he (j.quotient.symm.trans k.quotient)

end Impact

end Tidal.LongRange

end ThreeBody.Space
