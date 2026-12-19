module

public import Sail.Equation
public import Horizon.Spectrum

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

def gather (m : ι → ℝ) (u : Row ι ℝ) (l : Profile → ps) :=
  fun i j=>pc (grav m u i j) * l (tag m u i j)

lemma read_gather (m : ι → ℝ) (u : Row ι ℝ) :
    inferred m u=gather m u blend := by
  funext i j
  change -3*pc (grav m u i j)*first (tag m u i j)*invr (tag m u i j)^5=
    pc (grav m u i j)*(-3*first (tag m u i j)*invr (tag m u i j)^5)
  ring

lemma recover_sheet (m : ι → ℝ) (u : Row ι ℝ) (l : Profile → ps) (X : ι → ℝ) (i : ι) :
    sheet (gather m u l) (col X) i = ∑ g∈bins m u, l g * pc (rows m u g X i) := by
  simp only [sheet,gather,col,rows,actOn,sliceSum,map_sum,mul_sum]
  rw [Finset.sum_comm (s:=bins m u)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem _ (tagged m u i j)]
  · simp only [oneBin,ite_true,interaction,grav,map_mul,map_sub]
    ring
  intro g _ e
  simp [oneBin,Ne.symm e]

lemma recover_cut (σ : Label → ι) (m : ι → ℝ) (u : Row ι ℝ) (l : Profile → ps) (X : ι → ℝ) :
    cut σ (sheet (gather m u l) (col X))=
      ∑ g∈bins m u,l g • constV (cut σ (rows m u g X)) := by
  funext i
  simp only [Beam.cut,recover_sheet,Finset.sum_apply,constV,Pi.smul_apply,smul_eq_mul,map_sub,mul_sub,
    sum_sub_distrib]

def trace (σ : Label → ι) (m : ι → ℝ) (u : Row ι ℝ) (X Y Z : ι → ℝ) (g : Profile) :=
  tri (cut σ (rows m u g Z)) (cut σ X) (cut σ Y)

lemma read_watch (σ : Label → ι) (m : ι → ℝ) (u : Row ι ℝ) (l : Profile → ps) (X Y Z : ι → ℝ) :
    watch σ X Y (gather m u l) Z =
      ∑ g∈bins m u,l g * pc (trace σ m u X Y Z g) := by
  rw [watch,←cycle _ (constV (cut σ X)) (constV (cut σ Y)),recover_cut,tri,sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace,←const_tri,tri,smul_dotProduct,smul_eq_mul]

lemma branches (s : Separate m I q v u) : ∀ g∈bins m u, Branch g (denom g) (invr g) := by
  intro g hg
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hg
  exact (expect s i j).1

omit [Fintype ι] in
lemma hold (f : L.Holds X) (h : L.Holds Y) (e : area L.o L.a L.c X Y≠0)
    (w : ∀ σ : Label → ι,tri (cut σ Z) (cut σ X) (cut σ Y)=0) : L.Holds Z := by
  obtain ⟨l,r⟩ := own e
  have g := (Beam.fit e Z).mpr (fun _=>w _)
  obtain ⟨_,_,v⟩ := l.join r g e
  exact f.both h v

end Sail
