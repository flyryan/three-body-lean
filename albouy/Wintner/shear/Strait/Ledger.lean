module

public import Strait.Moment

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

/-- The scalar acceleration series, using a normalized inverse cube. -/
def push (m X : ι→ℝ) (J : ι→ι→ps) (P : ι→ps) :=
  fun i => ∑ j,pc (pull m X i j) * (edge X P i j * J i j)

def distSeries (X : ι→ℝ) (P B D : ι→ps) :=
  fun i j => edge X P i j * edge X P i j +
    edge X (bump B) i j * edge X (bump B) i j +
    edge X (bump D) i j * edge X (bump D) i j

def Lifted (m X : ι→ℝ) (J : ι→ι→ps) (P : ι→ps) : Prop :=
  ∀ i,δ (δ (P i)) = push m X J P i

structure Ledger (m X Y : ι→ℝ) (L : Grid ι) (α β γ : ℝ)
    (P B D : ι→ps) (J : ι→ι→ps) : Prop extends Plot X Y L where
  scale : γ ≠ 0
  p₀ : row P 0=X
  p₁ : Comb X Y (row P 1) α β
  b₀ : row B 0=Y
  d₀ : row D 0=γ • X
  b₁ : row B 1=0
  d₁ : row D 1=0
  j₀ : ∀ i j,i≠j → atₚ 0 (J i j)=1
  norm : ∀ i j,i≠j → distSeries X P B D i j^3*J i j^2=1
  drive₁ : Lifted m X J P
  drive₂ : Lifted m X J (bump B)
  drive₃ : Lifted m X J (bump D)
  flat : ∀ σ : Label→ι,tri (cut σ P) (cut σ B) (cut σ D)=0

structure Stage (L : Grid ι) (P B D : ι→ps) (N : ℕ) : Prop where
  psafe : ∀ k≤N+1,L.Holds (row P k)
  bsafe : ∀ k≤N,L.Holds (row B k)
  dsafe : ∀ k≤N+1,L.Holds (row D k)

lemma lift_rule (u : Lifted m X J P) (n : ℕ) (i : ι) :
    row P (n+2) i*((n:ℝ)+2)*((n:ℝ)+1) = row (push m X J P) n i := by
  have h := congrArg (atₚ n) (u i)
  simp only [PowerSeries.coeff_derivative,Nat.cast_add,Nat.cast_one] at h
  rw [show (n:ℝ)+2=n+1+1 by ring]
  exact h

lemma err_rule (u : Lifted m X J P) (n : ℕ) (L : Grid ι) (i : ι) :
    ((n:ℝ)+2)*((n:ℝ)+1)*L.err (row P (n+2)) i=L.err (row (push m X J P) n) i := by
  simp only [Grid.err,←lift_rule u]
  ring

lemma push_row (m X : ι→ℝ) (P : ι→ps) (J : ι→ι→ps) (k : ℕ) :
    row (push m X J P) k=mean m X (fun i j => atₚ k (edge X P i j*J i j)) := by
  ext i
  simp only [mean,push,row,map_sum,PowerSeries.coeff_C_mul]

lemma push_bump (m X : ι→ℝ) (P : ι→ps) (J : ι→ι→ps) :
    push m X J (bump P)=bump (push m X J P) := by
  funext i
  change push m X J (bump P) i = px*push m X J P i
  simp only [push,edge_bump,Finset.mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

end Strait
