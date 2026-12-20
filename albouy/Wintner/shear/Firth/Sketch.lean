module

public import Firth.Gain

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

structure Sketch (X Y : ι→ℝ) (L : Grid ι) (β γ : ℝ)
    (P B D : ι→ps) (J : ι→ι→ps) : Prop extends Plot X Y L where
  scale : γ ≠ 0
  p₀ : row P 0=X
  p₁ : ∃ α, Comb X Y (row P 1) α β
  b₀ : row B 0=Y
  d₀ : row D 0=γ • X
  d₁ : ∃ a, Comb X Y (row D 1) a 0
  j₀ : ∀ i j,i≠j → atₚ 0 (J i j)=1
  norm : ∀ i j,i≠j → distSeries X P B D i j^3*J i j^2=1
  flat : ∀ σ : Label→ι,tri (cut σ P) (cut σ B) (cut σ D)=0

omit [Fintype ι]
variable (l : Sketch X Y L β γ P B D J) (h : Stage L P B D N)
include l h

lemma Sketch.xt (n : ℕ) (hn : n≤N+1) :
    Tag X Y (fun i j => atₚ n (edge X P i j)) n (leg 1 β n) := by
  apply l.toPlot.trace (N:=N+1) _ l.p₁.choose_spec _ n hn
  · simp [l.p₀]
  exact fun k _ hk => h.psafe _ (by omega)

lemma Sketch.yt : Track X Y (N+1) (edge X (bump B)) (leg 0 1) := by
  apply l.toPlot.trace (α:=0)
  · simp [bump_head]
  · rw [bump_row,l.b₀]
    intro i j
    simp
  rintro (_|k) e hk
  · omega
  rw [bump_row]
  exact h.bsafe _ (by omega)

lemma Sketch.zt : Track X Y (N+1) (edge X (bump D)) (leg 0 0) := by
  apply l.toPlot.trace (α:=γ)
  · simp [bump_head]
  · rw [bump_row,l.d₀]
    intro i j
    simp [mul_sub]
  rintro (_|k) e hk
  · omega
  rw [bump_row]
  exact h.dsafe _ (by omega)

lemma Sketch.terminal : Track X Y (N+1) (edge X D) (leg γ 0) := by
  apply l.toPlot.trace (α:=l.d₁.choose)
  · simp [l.d₀,mul_sub]
  · exact l.d₁.choose_spec
  exact fun k _ hk => h.dsafe _ (by omega)

lemma Sketch.distance : Track X Y (N+1) (distSeries X P B D) (box β) := by
  have p : Track X Y (N+1) (edge X P) (leg 1 β) := l.xt h
  intro k hk
  rw [←norm_box]
  exact ((p.first p).add ((l.yt h).first (l.yt h)) |>.add ((l.zt h).first (l.zt h))) k hk

omit h in
lemma Sketch.dist₀ (i j : ι) (hij : i≠j) : atₚ 0 (distSeries X P B D i j)=1 := by
  have e : atₚ 0 (edge X P i j) = 1 := by
    have a := sub_ne_zero.mpr (l.sep.ne hij.symm)
    simp only [edge,PowerSeries.coeff_C_mul,map_sub,←show ∀ i,row P 0 i=atₚ 0 (P i)
      from fun _ => rfl,l.p₀,inv_mul_cancel₀ a]
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at e ⊢
  simp [distSeries,map_mul,e,edge_bump]

lemma Sketch.cube : Track X Y (N+1) J (front β) :=
  (l.distance h).gravity l.norm l.dist₀ l.j₀

omit h in
lemma Sketch.projection :
    atₚ 0 (slab L D P)=0 ∧
    atₚ 1 (slab L D P)=γ*β*area L.o L.a L.c X Y := by
  rw [slab_read,slab_next,l.p₀,l.d₀]
  have a := l.p₁.choose_spec L.a L.o
  have b := l.p₁.choose_spec L.c L.o
  have g := l.d₁.choose_spec L.a L.o
  have q := l.d₁.choose_spec L.c L.o
  simp only [area,Pi.smul_apply,smul_eq_mul,a,b,g,q]
  constructor <;> ring

lemma Sketch.triangle (i : ι) :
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

end Firth
