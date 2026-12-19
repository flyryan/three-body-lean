module

public import Ridge.Power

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


lemma Linear.next (w : Linear Y (actOn m u P Y)) (d : symmetric P)
    (a : ∀ i,0<m i) (b : Apart u) (g : P i j) (k : Y i≠Y j)
    (n : ι) (e : level m Y n≠0) :
    ∃ l,P n l ∧ level m Y n*(level m Y l-level m Y n)<0 := by
  obtain ⟨t,h,f⟩ := w.negative d a b g k
  have v : level m Y n*actOn m u P Y n<0 := by
    rw [f,mul_left_comm,←sq]
    exact mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero e)
  by_contra! c
  rw [actOn,sliceSum,mul_sum] at v
  refine v.not_ge (sum_nonneg ?_)
  intro l _
  split
  · rename_i q
    have r := c l q
    rw [diff] at r
    rw [interaction,mul_left_comm]
    have ln : 0≤len (u l-u n) := by rw [len,root_real];positivity
    exact mul_nonneg (mul_nonneg (a _).le (by positivity)) r
  simp

lemma step {g : Profile} (w : Linear Y (rows m u g Y))
    (a : ∀ i,0<m i) (b : Apart u) (d : tag m u i j=g) (k : level m Y i≠level m Y j)
    (n : ι) (e : level m Y n≠0) :
    ∃ l, tag m u n l=g ∧ level m Y n*(level m Y l-level m Y n)<0 := by
  exact w.next (sym m u g) a b d (show Y i≠Y j by
    rw [←sub_ne_zero,←diff m Y];exact sub_ne_zero.mpr k) n e

end Ridge
