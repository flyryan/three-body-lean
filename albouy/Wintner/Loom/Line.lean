module

public import Loom.Sheets

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}

open Wake
variable {P : ι→ι→ℝ} {T : ι→ℝ}

lemma expand (t : Comb X Y Z r s) (m T : ι→ℝ) (c : ∑ i,m i*T i=0) (o : ι) :
    link m T Z=r*link m T X+s*link m T Y := by
  have p : link m T Z=(∑ i,m i*T i*(Z i-Z o)) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,c,zero_mul,sub_zero,link]
  rw [p]
  simp only [t _ o,mul_add,sum_add_distrib]
  have d (x : ℝ) (W : ι→ℝ) :
      (∑ i,m i*T i*(x*(W i-W o)))=x*link m T W := by
    simp only [link,mul_left_comm (_ * T _) x,←mul_sum,mul_sub,sum_sub_distrib,←sum_mul,c,
      zero_mul,mul_zero,sub_zero]
  rw [d,d]

lemma comb_mid (p : ∀ i,0<m i) (t : Comb X Y Z r s) (i : ι) :
    level m Z i=r*level m X i+s*level m Y i := by
  have v := (sum_pos (s:=univ) (f:=m) (fun j _=>p j) ⟨i,mem_univ _⟩).ne'
  unfold level
  field_simp
  simp only [sum_mul,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  linear_combination m j * t i j

lemma balance (p : even P) (m : ι→ℝ) (X : ι→ℝ) :
    ∑ i,m i*flow m P X i=0 := by
  have l := symmetry p m (fun _=>1) X
  simpa [link,flow,mul_sum] using l

lemma stable_mid (p : ∑ i,m i*X i=0) : level m X=X := by funext i;simp [level,p]

lemma portion (t : Comb X Y Z r s) (m : ι→ℝ) (P : ι→ι→ℝ) (i : ι) :
    flow m P Z i=r*flow m P X i+s*flow m P Y i := by
  simp only [flow,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [t j i]
  ring

lemma flow_level (m : ι→ℝ) (P : ι→ι→ℝ) (X : ι→ℝ) :
    flow m P (level m X)=flow m P X := by
  funext i;simp only [flow,diff]

end Loom
