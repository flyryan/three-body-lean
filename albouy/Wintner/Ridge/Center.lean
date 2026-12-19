module

public import Ridge.Other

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


def level (m Y : ι → ℝ) (i : ι) :=
  Y i - (∑ i,m i * Y i)/(∑ i,m i)

lemma diff (m Y : ι → ℝ) (i j : ι) :
    level m Y i - level m Y j = Y i - Y j := by unfold level;ring

lemma at_mean (p : ∀ i,0<m i) (Y : ι → ℝ) (r : ι) :
    ∑ i,m i * level m Y i = 0 := by
  have a : 0<∑ i,m i :=
    Finset.sum_pos (fun i _=>p i) ⟨r,mem_univ _⟩
  simp only [level,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  rw [mul_div_cancel₀ _ a.ne',sub_self]

def symmetric (P : Face ι) := ∀ i j,P i j ↔ P j i

lemma tag_flip (m : ι→ℝ) (u : Row ι ℝ) (i j : ι) : tag m u i j=tag m u j i := by
  unfold tag profile
  rw [←neg_sub (u i) (u j),←neg_sub (force m u i) (force m u j)]
  simp only [neg_dotProduct,dotProduct_neg,neg_neg]

lemma sym (m : ι→ℝ) (u : Row ι ℝ) (g : Profile) : symmetric (oneBin m u g) :=
  fun i j => by unfold oneBin;rw [tag_flip m u i j]

lemma sym' (m : ι→ℝ) (u : Row ι ℝ) : symmetric (straightBin m u) :=
  fun i j => by unfold straightBin;rw [tag_flip m u i j]

def push (m : ι→ℝ) (u : Row ι ℝ) (P : Face ι) (Y : ι→ℝ) (i j : ι) :=
  if P i j then interaction m u Y i j else 0

omit [Fintype ι] in
lemma opposite (h : symmetric P) (m : ι→ℝ) (u : Row ι ℝ) (Y : ι→ℝ) (i j : ι) :
    m i*push m u P Y i j = -(m j*push m u P Y j i) := by
  simp only [push,h i j,interaction]
  rw [len_sub (u i) (u j)]
  split <;> ring

lemma resultant (h : symmetric P) (m : ι→ℝ) (u : Row ι ℝ) (Y : ι→ℝ) :
    ∑ i,m i * actOn m u P Y i = 0 := by
  change ∑ i,m i * (∑ j,push m u P Y i j)=0
  simp only [mul_sum]
  suffices (∑ i,∑ j,m i*push m u P Y i j) = -(∑ i,∑ j,m i*push m u P Y i j) by linarith
  conv_lhs => rw [Finset.sum_comm]
  simp only [←sum_neg_distrib]
  exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>opposite h _ _ _ _ _

end Ridge
