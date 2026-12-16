module

public import ThreeBody.SpaceFlyoutCoulombImpactProgMatch

/-! # The complete coefficient array recovers the scalar signal -/
@[expose] public section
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
namespace Program
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat

variable {S T₀ : Type} [Engine S] [Engine T₀]

lemma equality : Sim (Eq : S → S → Prop) := by
  constructor <;> intros <;> congr 1

omit [Engine S] in
lemma separate {x y : Layer S} (h : Agrees Eq x y) : x=y := by
  cases x
  cases y
  simp only [Layer.mk.injEq]
  exact ⟨h.a,h.b,h.c,h.d,h.e,h.f,h.g,h.h,h.i,h.j,h.p,h.core,h.tilt,h.recoil,h.outer,h.sqMean,h.sqDiff,h.mean,h.drift⟩

variable {m : Constants} {o : Initial} {v₀ : Rows} (l : Reduced m o v₀)
variable (I Λ : ℝ)
include l


theorem book_eq {t₀ : ℕ} (hn : n≤t₀) :
    book (input (data I Λ m o)) t₀ n=actual m v₀ n := by
  induction t₀ generalizing n with
  | zero =>
    obtain rfl : n=0 := by omega
    rw [start,origin l]
  | succ k ih =>
    rcases hn.eq_or_lt with rfl|hs
    · rw [present]
      apply Eq.trans _ (actual_step l I Λ (Nat.succ_pos k))
      apply separate
      apply equality.agree_step
      · constructor <;> rfl
      intro i hi
      rw [ih (Nat.lt_succ_iff.mp hi)]
      constructor <;> rfl
    rw [past _ (Nat.lt_succ_iff.mp hs)]
    exact ih (Nat.lt_succ_iff.mp hs)

theorem value_eq {N : ℕ} (hn : n≤N) :
    batch (input (data I Λ m o)) N n=signal I Λ v₀ n := by
  unfold batch
  rw [lag_real,book_eq l I Λ hn]
  rw [offset,book_eq l I Λ (show n-4≤N by omega)]
  rfl

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
