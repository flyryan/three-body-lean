module

public import Firth.Residual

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
include l h e

lemma Layout.long (i : ι) (z : ℝ) :
    (N+2:ℝ)*(N+1:ℝ)*L.err (row (pp z) (N+2)) i=
      times 1 β (front β) (N+1) * L.err (moment m X Y (N+1)) i :=
  respond l.along (fun z => (l.chart z).xt (h z)) (fun z => (l.chart z).cube (h z)) e i z

lemma Layout.lat (i : ι) (z : ℝ) :
    (N+2:ℝ)*(N+1:ℝ)*L.err (row (bb z) (N+1)) i=
      times 0 1 (front β) (N+1) * L.err (moment m X Y (N+1)) i := by
  have k := respond l.across (fun z => (l.chart z).yt (h z)) (fun z => (l.chart z).cube (h z)) e i z
  rwa [bump_row] at k

lemma Layout.farther (i : ι) (z : ℝ) :
    (N+3:ℝ)*(N+2:ℝ)*L.err (row (dd z) (N+2)) i=
      γ*front β (N+1) * L.err (moment m X Y (N+1)) i :=
  respond_late l.far (fun z => (l.chart z).terminal (h z)) (fun z => (l.chart z).cube (h z)) e i z

lemma Layout.zero_out (z : ℝ) (i : ι) : L.err (row (dd z) (N+2)) i=0 := by
  have c : times 1 β (front β) (N+1) = front β (N+1) + β*times 0 1 (front β) (N+1) := by
    simp [times]
  have p := l.long h e i z
  rw [c] at p
  apply mul_left_cancel₀ (show 2*((N:ℝ)+2)≠0 by positivity)
  rw [mul_zero]
  linear_combination l.farther h e i z - γ*p + γ*β*l.lat h e i z -
    ((N:ℝ)+2)*((N:ℝ)+1)*(l.chart z).triangle (h z) i

lemma Layout.moment (w : front β (N+1)≠0) :
    L.Holds (Strait.moment m X Y (N+1)) := by
  intro i
  have f := l.farther h e i 0
  rw [l.zero_out h e 0,mul_zero] at f
  exact (mul_eq_zero.mp f.symm).resolve_left (mul_ne_zero (l.chart 0).scale w)

end Firth
