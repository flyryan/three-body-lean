module

public import Firth.Guard

@[expose] public section
noncomputable section
namespace Firth
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset Strait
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
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}
variable {pp bb dd : ℝ → ι → ps} {jj : ℝ → ι → ι → ps}

variable (l : Layout m X Y L β γ pp bb dd jj)
  (h : ∀ z, Stage L (pp z) (bb z) (dd z) N) (e : Lower m X Y L (N+1))
include l

lemma Layout.start (z : ℝ) : Stage L (pp z) (bb z) (dd z) 0 where
  psafe := by
    intro k hk
    interval_cases k
    · rw [(l.chart z).p₀];exact (l.chart z).xGood
    exact (l.chart z).xGood.both (l.chart z).yGood (l.chart z).p₁.choose_spec
  bsafe := by
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk,(l.chart z).b₀];exact (l.chart z).yGood
  dsafe := by
    intro k hk
    interval_cases k
    · rw [(l.chart z).d₀]
      apply (l.chart z).xGood.both (l.chart z).yGood (p:=γ) (r:=0)
      intro i j
      simp [mul_sub]
    exact (l.chart z).xGood.both (l.chart z).yGood (l.chart z).d₁.choose_spec

include h e
lemma Layout.next (w : front β (N+1) ≠ 0) (z : ℝ) : Stage L (pp z) (bb z) (dd z) (N+1) where
  psafe := by
    intro k hk
    rcases lt_or_eq_of_le hk with b|rfl
    · exact (h z).psafe _ (Nat.le_of_lt_succ b)
    intro i
    have d := l.long h e i z
    rw [l.moment h e w i,mul_zero] at d
    exact (mul_eq_zero.mp d).resolve_left (by positivity)
  bsafe := by
    intro k hk
    rcases lt_or_eq_of_le hk with b|rfl
    · exact (h z).bsafe _ (Nat.le_of_lt_succ b)
    intro i
    have d := l.lat h e i z
    rw [l.moment h e w i,mul_zero] at d
    exact (mul_eq_zero.mp d).resolve_left (by positivity)
  dsafe := by
    intro k hk
    rcases lt_or_eq_of_le hk with b|rfl
    · exact (h z).dsafe _ (Nat.le_of_lt_succ b)
    exact l.zero_out h e z

omit h e in
lemma Layout.build (r : Regular (N+1) β) : (∀ z, Stage L (pp z) (bb z) (dd z) N) ∧ Lower m X Y L (N+1) := by
  induction N with
  | zero => exact ⟨l.start,fun k w=>by rw [show k=0 by omega];exact l.central⟩
  | succ n ih =>
    obtain ⟨h',e'⟩ := ih (fun k hk => r k (by omega))
    have w : front β (n+1) ≠ 0 := r (n+1) (by omega)
    refine ⟨l.next h' e' w,?_⟩
    intro k hk
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with b|rfl
    · exact e' k b
    exact l.moment h' e' w

end Firth
