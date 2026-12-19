module

public import Beam.Closure

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}

def Line (x : V ℝ) (u : Row ι ℝ) :=
  ∀ i j,u i-u j=(angle u x i-angle u x j) • x

def Independent (m : ι → ℝ) (u : Row ι ℝ) : Prop :=
  ¬ ∃ r : ℝ, ∀ i j, force m u j-force m u i=r • (u j-u i)

def rel (X A : ι → ℝ) (i j : ι) := (A j-A i)/(X j-X i)

omit [Fintype ι] in
lemma Line.project (l : Line x u) (k : x ⬝ᵥ y=0) (o i : ι) :
    u i ⬝ᵥ y=u o ⬝ᵥ y := by
  rw [←sub_eq_zero,←sub_dotProduct,l,smul_dotProduct,k,smul_zero]

omit [Fintype ι] in
lemma Line.inject (l : Line x u) (e : Apart u) : Function.Injective (angle u x) := by
  intro i j h
  exact by_contra fun d => e i j d (sub_eq_zero.mp ((l i j).trans (by rw [h,sub_self,zero_smul])))

lemma Line.field (l : Line x u) (m : ι → ℝ) : Line x (force m u) := by
  have a (i : ι) : force m u i=angle (force m u) x i • x := by
    simp only [angle,force,sum_dotProduct,Finset.sum_smul,smul_dotProduct,smul_eq_mul,mul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    nth_rw 2 [l j i]
    rw [sub_dotProduct]
    rfl
  intro i j
  rw [sub_smul,←a,←a]

omit [Fintype ι] in
lemma quotient {X A : ι → ℝ} (h : Function.Injective X) (i j : ι) :
    A j-A i = rel X A i j * (X j-X i) := by
  by_cases e : j=i
  · simp [e]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (h.ne e))).symm

lemma Line.aligned (l : Line x u) (e : Apart u) (m : ι → ℝ) :
    Aligned m u (rel (angle u x) (angle (force m u) x)) := by
  intro i j
  rw [l.field m j i,l j i,smul_smul,←quotient (l.inject e)]

lemma left_basis (L : Grid ι) (e : L.a≠L.o) (l : Line x u) (s : Apart u)
    (p : Independent m u) (g : L.Holds (angle u x)) (w : L.Holds (angle (force m u) x)) :
    area L.o L.a L.c (angle u x) (angle (force m u) x) ≠ 0 := by
  intro bad
  obtain ⟨r,k⟩ := L.rescale g w ((l.inject s).ne e) bad
  exact p ⟨r,fun i j=> by rw [l.field m j i,l j i,k,smul_smul]⟩

end Beam
