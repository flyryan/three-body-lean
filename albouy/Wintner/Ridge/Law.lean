module

public import Ridge.Center

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ} {k : ℝ}

open Sail

variable {P : Face ι}


lemma Linear.scalar (w : Linear Y (actOn m u P Y)) (d : symmetric P) (a : ∀ i,0<m i) :
    ∃ t : ℝ,∀ i,actOn m u P Y i=t*level m Y i := by
  obtain ⟨t,w⟩ := w
  refine ⟨t,fun i=>?_⟩
  apply mul_left_cancel₀ (show (∑ j,m j)≠0 from
    (sum_pos (fun j _=>a j) ⟨i,mem_univ _⟩).ne')
  rw [Finset.sum_mul,Finset.sum_mul]
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (show (∑ j,m j*actOn m u P Y j)-t*(∑ j,m j*level m Y j)=0 by
    rw [resultant d,at_mean a Y i,mul_zero,sub_zero])
  rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have b := w i j
  rw [←diff m Y] at b
  linear_combination m j*b

lemma loss (a : ∀ i,0<m i) (u : Row ι ℝ) (P : Face ι) (Y : ι→ℝ) (i j : ι) :
    m i*push m u P Y i j*(level m Y i-level m Y j)≤0 := by
  rw [diff,push]
  split
  · rw [interaction,←neg_sub (Y j) (Y i)]
    have g : 0≤len (u j-u i) := by rw [len,root_real];positivity
    have b : 0≤m i*(m j*(len (u j-u i))⁻¹^3)*(Y j-Y i)^2 :=
      mul_nonneg (mul_nonneg (a i).le (mul_nonneg (a j).le (by positivity))) (sq_nonneg _)
    linarith
  simp

lemma loss_lt (a : ∀ i,0<m i) (b : Apart u) (g : P i j) (w : Y i≠Y j) :
    m i*push m u P Y i j*(level m Y i-level m Y j)<0 := by
  rw [diff,push,ite_eq_left g,interaction,←neg_sub (Y j) (Y i)]
  have h := len_pos (sub_ne_zero.mpr (b j i (fun n=>w (congrArg Y n.symm))))
  have e : 0<m i*(m j*(len (u j-u i))⁻¹^3)*(Y j-Y i)^2 :=
    mul_pos (mul_pos (a i) (mul_pos (a j) (by positivity)))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr w.symm))
  linarith

end Ridge
