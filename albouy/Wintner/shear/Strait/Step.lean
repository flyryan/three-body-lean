module

public import Strait.Response

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]

variable (l : Ledger m X Y L α β γ P B D J) (h : Stage L P B D N)
include l h
variable (e : Lower m X Y L N)
include e

omit h e in
lemma Ledger.start : Stage L P B D 0 where
  psafe := by
    intro k hk
    interval_cases k
    · rw [l.p₀];exact l.xGood
    exact l.xGood.both l.yGood l.p₁
  bsafe := by
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk,l.b₀];exact l.yGood
  dsafe := by
    intro k hk
    interval_cases k
    · rw [l.d₀]
      apply l.xGood.both l.yGood (p:=γ) (r:=0)
      intro i j
      simp [mul_sub]
    rw [l.d₁]
    intro i
    simp [Grid.err]

lemma Ledger.next (w : front β N ≠ 0) : Stage L P B D (N+1) where
  psafe := by
    intro k hk
    rcases lt_or_eq_of_le hk with b|rfl
    · exact h.psafe _ (Nat.le_of_lt_succ b)
    intro i
    have d := l.long h e i
    rw [l.moment h e w i,mul_zero] at d
    exact (mul_eq_zero.mp d).resolve_left (by positivity)
  bsafe := by
    intro k hk
    rcases lt_or_eq_of_le hk with b|rfl
    · exact h.bsafe _ (Nat.le_of_lt_succ b)
    intro i
    have d := l.lat h e i
    rw [l.moment h e w i,mul_zero] at d
    exact (mul_eq_zero.mp d).resolve_left (by positivity)
  dsafe := by
    intro k hk
    rcases lt_or_eq_of_le hk with b|rfl
    · exact h.dsafe _ (Nat.le_of_lt_succ b)
    exact l.zero_out h e

omit h e in
lemma Ledger.test (r : Regular N β) : Stage L P B D N ∧ Lower m X Y L N := by
  induction N with
  | zero => exact ⟨l.start,fun _ w=>by omega⟩
  | succ n ih =>
    obtain ⟨h',e'⟩ := ih (fun k hk => r k (by omega))
    have w : front β n ≠ 0 := r n (by omega)
    refine ⟨l.next h' e' w,?_⟩
    intro k hk
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with b|rfl
    · exact e' k b
    exact l.moment h' e' w

end Strait
