module

public import Sail.Fourth

@[expose] public section
noncomputable section
namespace Sail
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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

lemma reduce {R : Type} [CommRing R] (P Q U A B D E F : V R) (a b c d : R) :
    Horizon.weighted 0 (a • A+b • B) (c • A+d • B) B A B 0
      P Q D U (c • E+d • F+D) F =
      4*tri A B D+a*tri A B F-c*tri A B E := by
  have h (p q : V R) : tri p q 0=0 := by rw [cycle,cycle,tri_zero]
  simp only [Horizon.weighted,tri_add₁,tri_add₂,tri_mul₁,tri_mul₂,diag1,diag3,h,mul_zero,
    zero_mul,add_zero]
  rw [anti A E B,anti A F B,anti A D B]
  ring

omit [Fintype ι] in
lemma ribbon_pair {W : ι → ℝ} (p : Comb X Y W a b₁) (σ : Label → ι) (α β : ℝ) :
    ribbon (α • cut σ X+β • cut σ Y) (cut σ W)=
      (pc α-px*pc a) • constV (cut σ X)+(pc β-px*pc b₁) • constV (cut σ Y) := by
  rw [p.read]
  funext k
  simp only [constV,ribbon,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
  ring

lemma varied (p : Comb (angle u x) (angle u y) (angle (force m u) y) c d)
    (K : ι → ι → ps) :
    sheet K (shifted m u y)=
    (0-px*pc c) • sheet K (col (angle u x))+(1-px*pc d) • sheet K (col (angle u y)) := by
  rw [←sheet_sum]
  apply sheet_shift
  intro i j
  have f := congrArg pc (p i j)
  simp only [map_add,map_mul,map_sub] at f
  simp only [shifted,col,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -px*f

omit [Fintype ι] in
lemma shared (f : ∀ i j,X i-X j=Y i-Y j) (σ : Label → ι) :
    cut σ X=cut σ Y := by
  funext k
  exact f _ _

lemma shared_sheet (f : ∀ i j,X i-X j=Y i-Y j) (D : ι → ι → ps) :
    sheet D (col X)=sheet D (col Y) := by
  apply sheet_shift
  intro i j
  simp only [col,←map_sub,f]

def aligned (u b : Row ι ℝ) (y z : V ℝ) : Prop :=
  ∀ i j,angle b z i-angle b z j=angle u y i-angle u y j

omit [Fintype ι] in
lemma aligned.read (e : aligned u b y z) (σ : Label → ι) :
    row (b ∘ σ) z=row (u ∘ σ) y := by
  rw [slice,slice,shared e]

def watch (σ : Label → ι) (X Y : ι → ℝ) (D : ι → ι → ps) (Z : ι → ℝ) :=
  tri (constV (cut σ X)) (constV (cut σ Y)) (cut σ (sheet D (col Z)))

end Sail
