module

public import ThreeBody.SpaceFlyoutCoulombScaleSite

/-! # Recovery of two scalar coefficients without a periodicity assumption -/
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

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
lemma at_rest (hk : 0 < k) (hr : Rest b k x₁) :
    b < 0 ∧ 0 < x₁ ∧ x₁ = (k/b)^2 := by
  unfold Rest at hr
  have hb : b < 0 := by
    by_contra! h
    exact hk.not_ge (hr.trans_le
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (Real.sqrt_nonneg _)))
  have hx : 0 < x₁ := by
    by_contra! hx
    rw [Real.sqrt_eq_zero_of_nonpos hx,mul_zero] at hr
    exact hk.ne' hr
  refine ⟨hb,hx,?_⟩
  rw [hr,div_pow,mul_pow,neg_sq,Real.sq_sqrt hx.le]
  field_simp [hb.ne]

def Constant (b k : ℝ) (p : ℝ → ℝ) :=
  b < 0 ∧ Tendsto p atTop (𝓝 ((k/b)^2))

variable (j : Pulse b₁ k₁ p) (other : Pulse b₂ k₂ q)
  (still : Calm (fun t => p t-q t))
include j other still

theorem outside (hn : ¬(k₁ = k₂ ∧ b₁ = b₂)) : Constant b₁ k₁ p := by
  have hm (x y : ℝ) (h : Site p q x y) :=
    at_rest j.pos (Site.rest h j other still hn)
  have hu : ∀ᶠ t in atTop, b₁ < 0 := of_sites j.bounded other.bounded
    (P:=fun _ _ => b₁ < 0) (fun x y he => Eventually.of_forall (fun _ => (hm x y he).1))
  exact ⟨hu.exists.choose_spec,limit_of_sites j.bounded other.bounded
    (g:=Prod.fst) continuous_fst (fun x y he => (hm x y he).2.2)⟩

/-- Apart from the constant case both coefficients and the asymptotic value
of the signal at each late time are identified by its short-time fluctuations.
The two signals need not admit a limiting period. -/
theorem inverse :
    (k₁ = k₂ ∧ b₁ = b₂ ∧ Tendsto (fun t => p t-q t) atTop (𝓝 0)) ∨
    (Constant b₁ k₁ p ∧ Constant b₂ k₂ q) := by
  by_cases h : k₁ = k₂ ∧ b₁ = b₂
  · refine Or.inl ⟨h.1,h.2,?_⟩
    exact limit_of_sites j.bounded other.bounded (g:=fun z => z.1-z.2)
      (continuous_fst.sub continuous_snd)
      (fun _ _ hf => sub_eq_zero.mpr (hf.equal j other still h.1 h.2))
  exact Or.inr ⟨outside j other still h,outside other j still.flip
    (fun h' => h ⟨h'.1.symm,h'.2.symm⟩)⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space
