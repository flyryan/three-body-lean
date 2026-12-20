module

public import LineGuard.Interpolate

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {n k : ℕ} {s : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
variable {l a w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {T X Y Z : Vec ℝ} {T' X' Y' Z' : Vec F}

def Image (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] (X : Vec ℝ) (Y : Vec F) :=
  ∀ i, Red A (X i) (Y i)

namespace Image

lemma add (x : Image A X X') (y : Image A Y Y') : Image A (X+Y) (X'+Y') :=
  fun i=> (x i).add (y i)

lemma scale {r : ℝ} {s : F} (x : Image A X X') (d : Red A r s) : Image A (r • X) (s • X') :=
  fun i=> d.mul (x i)

lemma det (x : Image A X X') (y : Image A Y Y') (z : Image A Z Z') :
    Red A (bracket X Y Z) (bracket X' Y' Z') := by
  rw [bracket_eq,bracket_eq]
  have h (i j k : Label) := ((x i).sub (x 0)).mul
    ((((y j).sub (y 0)).mul ((z k).sub (z 0))).sub
      (((y k).sub (y 0)).mul ((z j).sub (z 0))))
  exact ((h 1 2 3).add (h 2 3 1)).add (h 3 1 2)

lemma step {k : Pairs ℝ} {k' : Pairs F} (x : Image A X X')
    (y : ∀ i j, i≠j → Red A (k i j) (k' i j)) (z : Image A Z Z') :
    Image A (act X k Z) (act X' k' Z') := by
  have b (i j : Label) :
      Red A (X j*k i j*(Z j-Z i)) (X' j*k' i j*(Z' j-Z' i)) := by
    by_cases e : i=j
    · rw [e,sub_self,sub_self,mul_zero,mul_zero]
      exact .zero
    · exact ((x j).mul (y i j e)).mul ((z j).sub (z i))
  have h (i) : Red A (accel X k Z i) (accel X' k' Z' i) := by
    simp only [accel,Fin.sum_univ_four]
    exact (((b i 0).add (b i 1)).add (b i 2)).add (b i 3)
  intro i
  rw [act_entry,act_entry]
  exact (h i).sub (h 0)

lemma axis (j : Label) : Image A (axisAt j) (axisAt j) := by
  intro i
  unfold axisAt
  split
  · exact .one
  · exact .zero

lemma shape_at {r s : F} (d : Red A δ r) (u : Red A t s) : Image A (shape δ t) ![0,0,r,s] := by
  intro i
  fin_cases i
  · exact .zero
  · exact .zero
  · exact d
  · exact u

end Image

def grid : Vec F := sites 3 6
def weights : Vec F := ![195,52,21,780]
def lengths (i j : Label) := if i<j then grid j-grid i else grid i-grid j
def inverses (i j : Label) := (lengths i j)⁻¹^3
def opM := act weights inverses
def opH (v : Vec F) := act weights fun i j=>inverses i j*((v j-v i)/(grid j-grid i))

structure GridAt (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] (m X : Vec ℝ) (l : ℝ) : Prop where
  atX : Image A X grid
  order : StrictMono X
  atM : Image A m weights
  atL : Red A l 8

theorem PlaneAt.spec (h : PlaneAt A j₂ j₃ l (m 1) (m 2) (m 3)) (u : m 0=195)
    (s : 2<j₂) (r : j₂<j₃) : GridAt A m (sites j₂ j₃) l := by
  refine ⟨?_,?_,?_,h.rate⟩
  · intro i
    fin_cases i
    · exact .zero
    · exact .nat 2
    · exact h.base
    · exact h.endpt
  · intro i j d
    fin_cases i <;> fin_cases j <;> norm_num at d <;> norm_num [sites] <;> linarith
  · intro i
    fin_cases i
    · change Red A (m 0) 195
      rw [u]
      exact .nat 195
    · exact h.second
    · exact h.third
    · exact h.fourth

end LineGuard
