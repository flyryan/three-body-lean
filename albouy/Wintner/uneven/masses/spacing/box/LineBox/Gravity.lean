module

public import LineBox.Bounds
public import LineSeries.Algebra

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical
variable {μ X T U : Vec Ball} {m Y D E : Vec ℝ} {l : Ball} {L : ℝ}

def sumAt (μ : Vec Ball) (e : Pairs Ball) (T : Vec Ball) (i : Label) :=
  plus4 fun j=>μ j*e i j*(T j-T i)
def force (μ : Vec Ball) (e : Pairs Ball) (T : Vec Ball) (i : Label) :=
  sumAt μ e T i-sumAt μ e T 0
def shear (X T : Vec Ball) (i j : Label) :=
  if i=j then 0 else edges X i j*((T j-T i)/(X j-X i))
def basis (i j : Label) : Ball := if i=j then 1 else 0

def normal (μ X D : Vec Ball) := force μ (edges X) D
def mixed (μ X T D : Vec Ball) := force μ (shear X T) D
def trace (μ X : Vec Ball) :=
  normal μ X (basis 1) 1 + normal μ X (basis 2) 2 + normal μ X (basis 3) 3
def tangentBox (μ X : Vec Ball) (l : Ball) (D : Vec Ball) (i : Label) :=
  normal μ X D i + l * D i

lemma Matches.volume (x : Matches X Y) (t : Matches T D) (u : Matches U E) :
    Covers (triple X T U) (bracket Y D E) := by
  rw [←triple_eq]
  exact relation.det x t u

lemma Matches.force {e : Pairs Ball} {w : Pairs ℝ}
    (a : Matches μ m) (b : ∀ i j, Covers (e i j) (w i j)) (c : Matches T D) :
    Matches (LineBox.force μ e T) (act m w D) := by
  have z (i : Label) : Covers (sumAt μ e T i) (accel m w D i) := by
    unfold accel
    rw [←plus_univ]
    exact relation.four fun j=>((a j).mul (b i j)).mul ((c j).sub (c i))
  exact fun i=>(z i).sub (z 0)

lemma Matches.gravity (a : Matches μ m) (x : Matches X Y) (h : StrictMono Y) (t : Matches T D) :
    Matches (normal μ X T) (LineGuard.gravity m Y D) := a.force (x.edge h) t

lemma Matches.mixed (a : Matches μ m) (x : Matches X Y) (h : StrictMono Y)
    (t : Matches T D) (u : Matches U E) :
    Matches (LineBox.mixed μ X T U) (pair m Y D E) := by
  refine a.force (w:=LineGuard.tilt Y D) (e:=shear X T) ?_ u
  intro i j
  unfold shear LineGuard.tilt
  split
  next e =>
    subst j
    rw [sub_self,zero_div,mul_zero]
    exact Covers.zero
  · exact (x.edge h i j).mul (((t j).sub (t i)).div ((x j).sub (x i)))

lemma basis_ok (i : Label) : Matches (basis i) (axisAt i) := by
  intro j
  unfold basis axisAt
  split
  · exact Covers.one
  · exact Covers.zero

lemma Matches.trace (a : Matches μ m) (x : Matches X Y) (h : StrictMono Y) :
    Covers (LineBox.trace μ X) (tr (LineGuard.gravity m Y)) :=
  let e i:=a.gravity x h (basis_ok i) i
  ((e 1).add (e 2)).add (e 3)

lemma Matches.tangent (a : Matches μ m) (x : Matches X Y) (h : StrictMono Y)
    (b : Covers l L) (u : Matches U E) :
    Matches (tangentBox μ X l U) (LineGuard.tangent E (LineGuard.gravity m Y) L) :=
  fun i=>(a.gravity x h u i).add (b.mul (u i))

end LineBox
