module

public import Strait.Radial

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

structure Plot (X Y : ι→ℝ) (L : Grid ι) : Prop where
  sep : Function.Injective X
  xGood : L.Holds X
  yGood : L.Holds Y
  free : area L.o L.a L.c X Y≠0

def row (P : ι→ps) (k : ℕ) := fun i => atₚ k (P i)
def edge (X : ι→ℝ) (P : ι→ps) :=
  fun i j =>pc (X j-X i)⁻¹ * (P j-P i)

lemma tag_line (h : Function.Injective X) (w : Comb X Y (row P k) r s) :
    Tag X Y (fun i j=>atₚ k (edge X P i j)) 1 s := by
  have u := ((Tag.constant X Y r).raise (show 0<1 by decide)).add
    ((Tag.variable X Y).scale s)
  rw [mul_one,zero_add] at u
  apply u.congr
  intro i j hij
  have d := sub_ne_zero.mpr (h.ne hij.symm)
  have e := w j i
  unfold row at e
  simp only [edge,PowerSeries.coeff_C_mul,map_sub,e,rel]
  field_simp

lemma tag_head (h : Function.Injective X)
    (w : ∀ i j,row P k i-row P k j=r*(X i-X j)) :
    Tag X Y (fun i j=>atₚ k (edge X P i j)) 0 r := by
  apply (Tag.constant X Y r).congr
  intro i j hij
  have d := sub_ne_zero.mpr (h.ne hij.symm)
  have e := w j i
  unfold row at e
  simp only [edge,PowerSeries.coeff_C_mul,map_sub,e]
  field_simp

lemma Plot.trace (p : Plot X Y L) (u : ∀ i j,row P 0 i-row P 0 j=r*(X i-X j))
    (v : Comb X Y (row P 1) α β) (w : ∀ n,1<n → n≤N → L.Holds (row P n)) :
    Track X Y N (edge X P) (leg r β) := by
  intro n hn
  match n with
  | 0 => exact tag_head p.sep u
  | 1 => exact tag_line p.sep v
  | n+2 =>
    obtain ⟨c,d,e⟩ := p.xGood.join p.yGood (w (n+2) (by omega) hn) p.free
    exact (tag_line p.sep e).raise (by omega)

def bump (P : ι→ps) := fun i => px*P i

lemma bump_head (P : ι→ps) : row (bump P) 0 = 0 := by
  funext i
  simp [row,bump,PowerSeries.coeff_zero_eq_constantCoeff]

lemma bump_row (P : ι→ps) (n : ℕ) : row (bump P) (n+1)=row P n := by
  funext i
  simp [row,bump]

lemma edge_bump (X : ι→ℝ) (P : ι→ps) (i j : ι) :
    edge X (bump P) i j = px * edge X P i j := by
  unfold edge bump
  ring

end Strait
