module

public import Sail.Arrows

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

abbrev Face (ι : Type) := ι → ι → Prop

def sliceSum (P : Face ι) (f : ι → ι → ℝ) (i : ι) :=
  ∑ j,if P i j then f i j else 0

def actOn (m : ι → ℝ) (u : Row ι ℝ) (P : Face ι) (X : ι → ℝ) :=
  sliceSum P (interaction m u X)

variable {P : Face ι}

lemma actOn_linear (h : Comb X Y Z r s) (P : Face ι) (m : ι → ℝ) (u : Row ι ℝ) (i : ι) :
    actOn m u P Z i=r*actOn m u P X i+s*actOn m u P Y i := by
  simp only [actOn,sliceSum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split
  · simp only [interaction,h j i]
    ring
  ring

lemma image (m : ι → ℝ) (u : Row ι ℝ) (x : V ℝ) :
    (fun i => ∑ j, interaction m u (angle u x) i j)=angle (force m u) x := by
  funext i
  simp only [angle,force,sum_dotProduct,smul_dotProduct,sub_dotProduct,interaction,smul_eq_mul]

def cone (P : Face ι) (X Y : ι → ℝ) :=
  ∃ a b c : ℝ, regular a b c ∧ ∀ i j,P i j →
    a*(X j-X i)^2+b*(X j-X i)*(Y j-Y i)+c*(Y j-Y i)^2=0

lemma part (w : Chords.Placed X Y u) (h : Chords.Placed X Y W) (e : Apart u)
    (d : cone P X Y) (x : L.Holds (actOn m u P X)) (y : L.Holds (actOn m u P Y))
    (k : Idx) : L.Holds (actOn m W P (fun i=>W i k)) := by
  obtain ⟨r,s,g⟩ := w
  obtain ⟨v,t,f⟩ := h
  obtain ⟨a,p,b,n,b₁⟩ := d
  obtain ⟨α,β,l⟩ := interpolate n (repair_along r s v t k)
  have j (i : ι) : actOn m W P (fun i=>W i k) i=
      α*actOn m u P X i+β*actOn m u P Y i := by
    simp only [actOn,sliceSum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases z : j=i
    · subst j;simp [interaction]
    split
    next ne =>
      have c := l _ _ (b₁ i j ne)
      have b := (len_pos (sub_ne_zero.mpr (e j i z))).ne'
      rw [repair,combine,combine,←g j i,←f j i,Pi.sub_apply] at c
      simp only [interaction]
      have n : (len (u j-u i))⁻¹^3 * len (u j-u i)^3 = 1 := by
        rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero 3 b)]
      linear_combination (m j*(len (u j-u i))⁻¹^3)*c -
        (m j*(len (W j-W i))⁻¹^3*(W j k-W i k))*n
    ring
  exact x.both y (p:=α) (r:=β) (fun i k => by rw [j,j]; ring)

end Sail
