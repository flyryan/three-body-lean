module

public import Strait.Area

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

omit h in
lemma Ledger.projection :
    atₚ 0 (slab L D P)=0 ∧
    atₚ 1 (slab L D P)=γ*β*area L.o L.a L.c X Y := by
  rw [slab_read,slab_next,l.p₀,l.d₀,l.d₁]
  have a := l.p₁ L.a L.o
  have b := l.p₁ L.c L.o
  simp only [area,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,a,b]
  constructor <;> ring

lemma Ledger.triangle (i : ι) :
    L.err (row D (N+2)) i - γ*L.err (row P (N+2)) i +
      γ*β*L.err (row B (N+1)) i=0 := by
  have hd : ∀ k<N+2,atₚ k (off L D i)=0 := fun k h' => by
    rw [off_read]; exact h.dsafe _ (by omega) _
  have hp : ∀ k<N+2,atₚ k (off L P i)=0 := fun k h' => by
    rw [off_read]; exact h.psafe _ (by omega) _
  have hb : ∀ k<N+1,atₚ k (off L B i)=0 := fun k h' => by
    rw [off_read]; exact h.bsafe _ (by omega) _
  have e := l.flat (pick L.o L.a L.c i)
  rw [triplet] at e
  have w := congrArg (atₚ (N+2)) e
  rw [map_add,map_sub,map_zero,hold_mul _ _ hd,hold_mul _ _ hp,
    hold_next _ _ hb l.projection.1,l.projection.2,slab_read,slab_read,
    off_read,off_read,off_read,l.p₀,l.b₀,l.d₀] at w
  have t : area L.o L.a L.c (γ • X) Y = γ*area L.o L.a L.c X Y := by
    simp only [area,Pi.smul_apply,smul_eq_mul]
    ring
  rw [t] at w
  apply mul_left_cancel₀ l.free
  rw [mul_zero]
  linear_combination w

end Strait
