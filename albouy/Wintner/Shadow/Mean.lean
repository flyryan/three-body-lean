module

public import Shadow.Factor

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

open Ridge
variable {A B : ι→ι→ℝ} {g : Profile} {D E : ι→ι→ps} {l : Profile → ps}

variable {W' : Row ι ℝ} {F : ι→ℝ}
local notation "Y₀" => angle u y
local notation "X₀" => angle u x
local notation "Z₀" => offset m u x k

def parcel (m : ι→ℝ) (u : Row ι ℝ) (Z F Y : ι→ℝ) (g : Profile) (i j : ι) :=
  if tag m u i j=g then bias m u i j * product Z F i j * (Y j-Y i) else 0

lemma swap (i j : ι) :
    m i*parcel m u Z F Y g i j = -(m j*parcel m u Z F Y g j i) := by
  simp only [parcel,tag_flip m u i j,bias,pairs,product]
  rw [len_sub (u i) (u j)]
  split <;> ring

lemma cancel :
    ∑ i,m i*gradient m u Z F Y g i = 0 := by
  change ∑ i,m i*(∑ j,parcel m u Z F Y g i j)=0
  simp only [mul_sum]
  suffices (∑ i,∑ j,m i*parcel m u Z F Y g i j) =
    -(∑ i,∑ j,m i*parcel m u Z F Y g i j) by linarith
  conv_lhs => rw [Finset.sum_comm]
  simp only [←sum_neg_distrib]
  exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>swap (m:=m) (u:=u) (Z:=Z) (F:=F) (Y:=Y) (g:=g) j i

lemma rescale (w : Ridge.Linear Y (gradient m u Z F Y g)) (a : ∀ i,0<m i) :
    ∃ t : ℝ,∀ i,gradient m u Z F Y g i=t*level m Y i := by
  obtain ⟨t,w⟩ := w
  refine ⟨t,fun i=>?_⟩
  apply mul_left_cancel₀ (show (∑ j,m j)≠0 from
    (sum_pos (fun j _=>a j) ⟨i,mem_univ _⟩).ne')
  rw [Finset.sum_mul,Finset.sum_mul]
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (show (∑ j,m j*gradient m u Z F Y g j)-t*(∑ j,m j*level m Y j)=0 by
    rw [cancel,at_mean a Y i,mul_zero,sub_zero])
  rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have h := w i j
  rw [←diff m Y] at h
  linear_combination m j*h

end Shadow
