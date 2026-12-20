module

public import Strait.Ledger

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

lemma Ledger.xt (n : ℕ) (hn : n≤N) :
    Tag X Y (fun i j => atₚ n (edge X P i j)) n (leg 1 β n) := by
  apply l.toPlot.trace (N:=N) _ l.p₁ _ n hn
  · simp [l.p₀]
  exact fun k _ hk => h.psafe _ (by omega)

lemma Ledger.yt : Track X Y N (edge X (bump B)) (leg 0 1) := by
  apply l.toPlot.trace (α:=0)
  · simp [bump_head]
  · rw [bump_row,l.b₀]
    intro i j
    simp
  rintro (_|k) e hk
  · omega
  rw [bump_row]
  exact h.bsafe _ (by omega)

lemma Ledger.zt : Track X Y N (edge X (bump D)) (leg 0 0) := by
  apply l.toPlot.trace (α:=γ)
  · simp [bump_head]
  · rw [bump_row,l.d₀]
    intro i j
    simp [mul_sub]
  rintro (_|k) e hk
  · omega
  rw [bump_row]
  exact h.dsafe _ (by omega)

lemma Ledger.terminal : Track X Y N (edge X D) (leg γ 0) := by
  apply l.toPlot.trace (α:=0)
  · simp [l.d₀,mul_sub]
  · rw [l.d₁]
    intro i j
    simp
  exact fun k _ hk => h.dsafe _ (by omega)

lemma Ledger.distance : Track X Y N (distSeries X P B D) (box β) := by
  have p : Track X Y N (edge X P) (leg 1 β) := l.xt h
  intro k hk
  rw [←norm_box]
  exact ((p.first p).add ((l.yt h).first (l.yt h)) |>.add ((l.zt h).first (l.zt h))) k hk

omit h in
lemma Ledger.dist₀ (i j : ι) (hij : i≠j) : atₚ 0 (distSeries X P B D i j)=1 := by
  have e : atₚ 0 (edge X P i j) = 1 := by
    have a := sub_ne_zero.mpr (l.sep.ne hij.symm)
    simp only [edge,PowerSeries.coeff_C_mul,map_sub,←show ∀ i,row P 0 i=atₚ 0 (P i)
      from fun _ => rfl,l.p₀,inv_mul_cancel₀ a]
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at e ⊢
  simp [distSeries,map_mul,e,edge_bump]

lemma Ledger.cube : Track X Y N J (front β) :=
  (l.distance h).gravity l.norm l.dist₀ l.j₀

end Strait
