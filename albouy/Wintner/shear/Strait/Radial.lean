module

public import Strait.Top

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

def front (β : ℝ) (n : ℕ) := (wave n).eval β

lemma first_front (β : ℝ) : front β 0=1 := by simp [front,wave]

lemma box_step (β : ℝ) (n : ℕ) :
    front β (n+1) = ∑ k∈range (n+1),weight n k*(box β (k+1)*front β (n-k)) := by
  cases n with
  | zero =>
    norm_num [front,wave,weight,box]
    ring
  | succ n =>
    rw [sum_range_succ',sum_range_succ']
    have h : (∑ k∈range n,weight (n+1) (k+2) *
        (box β (k+3)*front β (n+1-(k+2))))=0 := by simp [box]
    rw [h,zero_add]
    simp only [zero_add,Nat.add_sub_cancel,Nat.sub_zero,front,wave,box,eval_add,eval_mul,eval_C,
      eval_X,eval_one,eval_pow]
    ring

lemma Track.gravity (p : Track X Y N E (box β))
    (h : ∀ i j,i≠j → E i j^3 * J i j^2 = 1)
    (h₀ : ∀ i j,i≠j → atₚ 0 (E i j)=1)
    (k₀ : ∀ i j,i≠j → atₚ 0 (J i j)=1) :
    Track X Y N J (front β) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [first_front]
      exact (Tag.constant X Y 1).congr k₀
    | succ n =>
      have g :
          Tag X Y (fun i j => ∑ k∈range (n+1),weight n k*
            (atₚ (k+1) (E i j)*atₚ (n-k) (J i j))) (n+1)
            (∑ k∈range (n+1),weight n k*(box β (k+1)*front β (n-k))) := by
        apply Tag.sum (f:=fun k i j => weight n k*
          (atₚ (k+1) (E i j)*atₚ (n-k) (J i j)))
        intro k hk
        have a := mem_range.mp hk
        have t := ((p (k+1) (by omega)).mul (ih (n-k) (by omega) (by omega))).scale (weight n k)
        rwa [show k+1+(n-k)=n+1 by omega] at t
      rw [box_step]
      exact g.congr (fun i j hij => drive (h i j hij) (h₀ i j hij) n)

end Strait
