module

public import Strait.Signal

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

lemma Ledger.long (i : ι) :
    (N+2:ℝ)*(N+1:ℝ)*L.err (row P (N+2)) i=
      times 1 β (front β) N * L.err (moment m X Y N) i := by
  have p : Track X Y N (edge X P) (leg 1 β) := l.xt h
  rw [err_rule l.drive₁,push_row]
  exact (p.first (l.cube h) N le_rfl).response e i

lemma Ledger.lat (i : ι) :
    (N+2:ℝ)*(N+1:ℝ)*L.err (row B (N+1)) i=
      times 0 1 (front β) N * L.err (moment m X Y N) i := by
  have t := err_rule l.drive₂ N L i
  rw [bump_row,push_row] at t
  rw [t]
  exact ((l.yt h).first (l.cube h) N le_rfl).response e i

lemma Ledger.out (i : ι) :
    (N+3:ℝ)*(N+2:ℝ)*L.err (row D (N+2)) i=
      γ*front β N * L.err (moment m X Y N) i := by
  have t := err_rule l.drive₃ (N+1) L i
  rw [bump_row,push_bump,bump_row,push_row,Nat.cast_add,Nat.cast_one,
    show (N:ℝ)+1+2=N+3 by ring,show (N:ℝ)+1+1=N+2 by ring] at t
  rw [t]
  have a : times γ 0 (front β) N=γ*front β N := by cases N <;> simp [times]
  rw [←a]
  exact ((l.terminal h).first (l.cube h) N le_rfl).response e i

lemma Ledger.zero_out (i : ι) : L.err (row D (N+2)) i=0 := by
  have c : times 1 β (front β) N= front β N + β*times 0 1 (front β) N := by
    cases N <;> simp [times]
  have p := l.long h e i
  rw [c] at p
  apply mul_left_cancel₀ (show 2*((N:ℝ)+2)≠0 by positivity)
  rw [mul_zero]
  linear_combination l.out h e i - γ*p + γ*β*l.lat h e i -
    ((N:ℝ)+2)*((N:ℝ)+1)*l.triangle h i

lemma Ledger.moment (w : front β N≠0) :
    L.Holds (Strait.moment m X Y N) := by
  intro i
  have f := l.out h e i
  rw [l.zero_out h e,mul_zero] at f
  exact (mul_eq_zero.mp f.symm).resolve_left (mul_ne_zero l.scale w)

end Strait
