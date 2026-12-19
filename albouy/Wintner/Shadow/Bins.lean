module

public import Shadow.Rule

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

def basket (m : ι→ℝ) (u : Row ι ℝ) (A : ι→ι→ℝ) (g : Profile) (Y : ι→ℝ) : ι→ℝ :=
  fun i=>∑ j,if tag m u i j=g then bias m u i j * A i j * (Y j-Y i) else 0

def collect (m : ι→ℝ) (u : Row ι ℝ) (A : ι→ι→ℝ) (l : Profile→ps) :=
  fun i j=>pc (bias m u i j*A i j)*l (tag m u i j)

def size (σ : Label→ι) (m : ι→ℝ) (u : Row ι ℝ) (A : ι→ι→ℝ) (X Y : ι→ℝ) (g : Profile) :=
  tri (cut σ (basket m u A g Y)) (cut σ X) (cut σ Y)

lemma read_sheet (i : ι) :
    sheet (collect m u A l) (col Y) i =
      ∑ g∈bins m u,l g*pc (basket m u A g Y i) := by
  simp only [sheet,collect,col,basket,map_sum,mul_sum]
  rw [Finset.sum_comm (s:=bins m u)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem _ (tagged m u i j)]
  · simp only [ite_true,map_mul,map_sub]
    ring
  intro g _ e
  simp [Ne.symm e]

lemma read_cut (σ : Label→ι) :
    cut σ (sheet (collect m u A l) (col Y))=
      ∑ g∈bins m u,l g • constV (cut σ (basket m u A g Y)) := by
  funext i
  simp only [Beam.cut,read_sheet,Finset.sum_apply,constV,Pi.smul_apply,smul_eq_mul,map_sub,mul_sub,
    sum_sub_distrib]

lemma bin_watch (σ : Label→ι) (X Y : ι→ℝ) (A : ι→ι→ℝ) (l : Profile→ps) :
    watch σ X Y (collect m u A l) Y = ∑ g∈bins m u,l g * pc (size σ m u A X Y g) := by
  rw [watch,←cycle _ (constV (cut σ X)) (constV (cut σ Y)),read_cut,tri,sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [size,←const_tri,tri,smul_dotProduct,smul_eq_mul]

lemma watch_sub (σ : Label→ι) (X Y : ι→ℝ) (D E : ι→ι→ps) :
    watch σ X Y (D-E) Y=watch σ X Y D Y-watch σ X Y E Y := by
  have h : sheet (D-E) (col Y)=sheet D (col Y)-sheet E (col Y) := by
    funext i
    simp only [sheet,Pi.sub_apply,sub_mul,sum_sub_distrib]
  have f (a b : ι→ps) : cut σ (a-b)=cut σ a-cut σ b := by
    funext i
    simp only [Beam.cut,Pi.sub_apply]
    ring
  rw [watch,h,f,tri_sub₃]; rfl

lemma watch_scale (σ : Label→ι) (X Y : ι→ℝ) (D : ι→ι→ps) (a : ps) :
    watch σ X Y (a • D) Y=a*watch σ X Y D Y := by
  have h := sheet_scale D (col Y) a 1
  rw [one_smul,mul_one] at h
  rw [watch,h,cut_scale,tri_mul₃]; rfl

end Shadow
