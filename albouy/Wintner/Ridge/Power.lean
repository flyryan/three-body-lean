module

public import Ridge.Law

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


lemma weight_neg {f : ι → ℝ} (x : ∀ j,f j≤0) (h : f i<0) : (∑ j,f j)<0 := by
  have a : (∑ j,f j)<∑ _ : ι,(0:ℝ) :=
    Finset.sum_lt_sum (fun j _=>x j) ⟨i,mem_univ _,h⟩
  simpa using a

lemma energy (h : symmetric P) (a : ∀ i,0<m i) (b : Apart u) (g : P i j) (w : Y i≠Y j) :
    (∑ i,m i*actOn m u P Y i*level m Y i)<0 := by
  let F := fun i j=>m i*push m u P Y i j*(level m Y i-level m Y j)
  have d : (∑ i, ∑ j,F i j)<0 := weight_neg
    (fun _=>sum_nonpos (fun _ _=>loss a u P Y _ _))
    (weight_neg (fun _=>loss a u P Y _ _) (loss_lt a b g w))
  let G := fun i j=>m i*push m u P Y i j*level m Y i
  have e (i j) : F i j=G i j+G j i := by
    dsimp only [F,G]
    rw [opposite h m u Y j i]
    ring
  have p : ∑ i,∑ j,G i j = ∑ i,m i*actOn m u P Y i*level m Y i := by
    simp only [G,actOn,sliceSum,push,mul_sum,sum_mul]
  have z : ∑ i,∑ j,G j i = ∑ i,∑ j,G i j := Finset.sum_comm
  simp only [e,sum_add_distrib,z,p] at d
  linarith

lemma Linear.negative (w : Linear Y (actOn m u P Y)) (d : symmetric P)
    (a : ∀ i,0<m i) (b : Apart u) (g : P i j) (k : Y i≠Y j) :
    ∃ t : ℝ,t<0 ∧ ∀ i,actOn m u P Y i=t*level m Y i := by
  obtain ⟨t,e⟩ := w.scalar d a
  refine ⟨t,?_,e⟩
  by_contra! p
  refine (energy d a b g k).not_ge (sum_nonneg fun i _ => ?_)
  rw [e,←mul_assoc,mul_assoc _ (level m Y i),←sq]
  exact mul_nonneg (mul_nonneg (a i).le p) (sq_nonneg _)

end Ridge
