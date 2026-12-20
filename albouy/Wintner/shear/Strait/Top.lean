module

public import Strait.Polynomial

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

def times (r s : ℝ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => r*b 0
  | n+1 => r*b (n+1)+s*b n

def leg (r s : ℝ) : ℕ → ℝ
  | 0 => r
  | 1 => s
  | _+2 => 0

def Track (X Y : ι→ℝ) (N : ℕ) (E : ι→ι→ps) (b : ℕ→ℝ) :=
  ∀ k≤N, Tag X Y (fun i j=>atₚ k (E i j)) k (b k)

lemma Track.add (e : Track X Y N E b₁) (h : Track X Y N J b₂) :
    Track X Y N (fun i j => E i j+J i j) (fun k => b₁ k+b₂ k) := by
  intro k hk
  simpa only [map_add] using (e k hk).add (h k hk)

lemma Track.squeeze (e : Track X Y N E b₁) (h : k≤N) : Track X Y k E b₁ :=
  fun _ r => e _ (r.trans h)

lemma Track.mul (e : Track X Y N E b₁) (h : Track X Y N J b₂) :
    Track X Y N (fun i j => E i j*J i j)
      (fun k => ∑ ℓ∈range (k+1), b₁ ℓ*b₂ (k-ℓ)) := by
  intro k hk
  simp only [convolve]
  apply Tag.sum (f:=fun ℓ i j => atₚ ℓ (E i j)*atₚ (k-ℓ) (J i j))
  intro ℓ hℓ
  have hl : ℓ≤k := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
  have v := (e ℓ (hl.trans hk)).mul (h (k-ℓ) ((Nat.sub_le _ _).trans hk))
  rwa [Nat.add_sub_of_le hl] at v

lemma early (n : ℕ) (r s : ℝ) (e : ℕ→ℝ) :
    (∑ k∈range (n+1),leg r s k*e (n-k))=times r s e n := by
  cases n with
  | zero => simp [times,leg]
  | succ n =>
    rw [sum_range_succ',sum_range_succ']
    simp [leg,times,add_comm]

lemma Track.first (e : Track X Y N E (leg r s)) (h : Track X Y N J b₂) :
    Track X Y N (fun i j => E i j*J i j) (times r s b₂) := by
  intro k hk
  rw [←early]
  exact e.mul h k hk

def box (β : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2*β
  | 2 => 1+β^2
  | _+3 => 0

lemma norm_box (β : ℝ) (k : ℕ) :
    times 1 β (leg 1 β) k + times 0 1 (leg 0 1) k + times 0 0 (leg 0 0) k = box β k := by
  match k with
  | 0 | _+3 => simp [times,leg,box]
  | 1 | 2 => simp [times,leg,box]; ring

end Strait
