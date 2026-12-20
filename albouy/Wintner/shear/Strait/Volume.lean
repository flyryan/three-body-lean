module

public import Strait.Norm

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
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

lemma tri_read {u v w : ℝ→V ℝ} {U W R : V ps}
    (a : ∀ i,Reads t (fun s=>u s i) (U i)) (b : ∀ i,Reads t (fun s=>v s i) (W i))
    (c : ∀ i,Reads t (fun s=>w s i) (R i)) :
    Reads t (fun s=>tri (u s) (v s) (w s)) (tri U W R) := by
  simp only [tri,Matrix.vec3_dotProduct,cross_apply,Matrix.cons_val]
  refine (((a 0).mul ?_).add ((a 1).mul ?_)).add ((a 2).mul ?_)
  · exact ((b 1).mul (c 2)).sub ((b 2).mul (c 1))
  · exact ((b 2).mul (c 0)).sub ((b 0).mul (c 2))
  exact ((b 0).mul (c 1)).sub ((b 1).mul (c 0))

omit [Fintype ι] in
lemma cut_bump (σ : Label→ι) (B : ι→ps) :
    Beam.cut σ (bump B)=px • Beam.cut σ B := by
  funext i
  simp only [Beam.cut,bump,Pi.smul_apply,smul_eq_mul,mul_sub]

variable (s₀ : Four.Physical m I q v) (h₀ : t∈I)
include s₀ h₀

lemma row_read (σ : Label→ι) (o : ι) (x : V ℝ) (i : Idx) :
    Reads t (fun r => Horizon.row (q r ∘ σ) x i)
      (Beam.cut σ (column q v t o x) i) := by
  have e := (view_read s₀ h₀ o x (σ i.succ)).sub (view_read s₀ h₀ o x (σ 0))
  simp only [view_diff] at e
  simp only [row_entry,Function.comp_apply]
  exact e

lemma volume (h : ∀ᶠ r in 𝓝 t,leanOn (q r)) (o : ι) (x y z : V ℝ)
    (b : column q v t o y=bump B) (d : column q v t o z=bump D)
    (σ : Label→ι) :
    tri (Beam.cut σ (column q v t o x)) (Beam.cut σ B) (Beam.cut σ D)=0 := by
  have e := (tri_read (u:=fun r=>Horizon.row (q r ∘ σ) x)
    (v:=fun r=>Horizon.row (q r ∘ σ) y) (w:=fun r=>Horizon.row (q r ∘ σ) z)
    (row_read s₀ h₀ σ o x) (row_read s₀ h₀ σ o y)
    (row_read s₀ h₀ σ o z)).zero (h.mono fun _ a => (a.slice σ).vanish x y z)
  rw [b,d,cut_bump,cut_bump,tri_mul₂,tri_mul₃] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left PowerSeries.X_ne_zero)).resolve_left
    PowerSeries.X_ne_zero

end Strait
