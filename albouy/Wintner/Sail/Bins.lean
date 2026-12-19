module

public import Sail.Piece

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

def tag (m : ι → ℝ) (u : Row ι ℝ) (i j : ι) :=
  profile (u j-u i) (force m u j-force m u i)

def bins (m : ι → ℝ) (u : Row ι ℝ) : Finset Profile :=
  Finset.univ.image (fun w : ι × ι=>tag m u w.1 w.2)

lemma tagged (m : ι → ℝ) (u : Row ι ℝ) (i j : ι) : tag m u i j∈bins m u :=
  Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

def oneBin (m : ι → ℝ) (u : Row ι ℝ) (g : Profile) : Face ι :=
  fun i j=>tag m u i j=g

def straightBin (m : ι → ℝ) (u : Row ι ℝ) : Face ι :=
  fun i j=> ¬mixed (tag m u i j)

def rows (m : ι → ℝ) (u : Row ι ℝ) (g : Profile) := actOn m u (oneBin m u g)

def splitSum (m : ι → ℝ) (u : Row ι ℝ) (f : ι → ι → ℝ) (i : ι) :=
  ∑ g∈(bins m u).filter mixed,sliceSum (oneBin m u g) f i

lemma divide (m : ι → ℝ) (u : Row ι ℝ) (f : ι → ι → ℝ) (i : ι) :
    (∑ j,f i j)=sliceSum (straightBin m u) f i+splitSum m u f i := by
  simp only [splitSum,sliceSum]
  rw [Finset.sum_comm (s:=(bins m u).filter mixed),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : mixed (tag m u i j)
  · rw [Finset.sum_eq_single_of_mem (tag m u i j) (Finset.mem_filter.mpr ⟨tagged m u i j,h⟩)]
    · simp [straightBin,oneBin,h]
    exact fun q _ r=>ite_eq_right (show ¬oneBin m u q i j from Ne.symm r)
  have z (q : Profile) (r : q∈(bins m u).filter mixed) : tag m u i j≠q := by
    intro b
    exact h (b.symm ▸ (Finset.mem_filter.mp r).2)
  rw [Finset.sum_eq_zero (s:=(bins m u).filter mixed)
    (f:=fun q=>if oneBin m u q i j then f i j else 0)
    (fun q w=>ite_eq_right (show ¬oneBin m u q i j from z q w))]
  rw [ite_eq_left (show straightBin m u i j from h),add_zero]

lemma collected {f : ι → ι → ℝ} (p : ∀ g∈bins m u,mixed g →
    L.Holds (sliceSum (oneBin m u g) f)) : L.Holds (splitSum m u f) := by
  have h := Grid.collection (L:=L) (S:=(bins m u).filter mixed)
    (f:=fun g=>sliceSum (oneBin m u g) f)
    (fun g z=>p g (Finset.mem_filter.mp z).1 (Finset.mem_filter.mp z).2) (fun _=>1)
  simp only [mul_one] at h
  exact h

lemma other (k : L.Holds (angle (force m u) x))
    (p : ∀ g∈bins m u,mixed g → L.Holds (rows m u g (angle u x))) :
    L.Holds (actOn m u (straightBin m u) (angle u x)) := by
  have h := collected (m:=m) (u:=u) (f:=interaction m u (angle u x)) p
  rw [←image] at k
  intro i
  have e := k i
  have l := h i
  simp only [Grid.err,divide m u (interaction m u (angle u x))] at e
  unfold Grid.err at l
  unfold Grid.err actOn
  linear_combination e-l

end Sail
