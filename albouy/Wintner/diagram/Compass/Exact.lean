module

public import Compass.Vote

@[expose] public section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- Rational input with an arbitrary order of the four labels. -/
structure Input where
  mass : Label → ℚ
  data : Table ℚ

namespace Input

def build (a b c d ab ac ad bc bd cd : ℚ) : Input :=
  ⟨![a,b,c,d],![![0,ab,ac,ad],![ab,0,bc,bd],![ac,bc,0,cd],![ad,bd,cd,0]]⟩

noncomputable def masses (x : Input) : Label → ℝ := fun i=>x.mass i
noncomputable def squares (x : Input) : Table ℝ := fun i j=>x.data i j

def det (A : Square ℚ) :=
  A 0 0*A 1 1*A 2 2 - A 0 0*A 1 2*A 2 1 -
  A 0 1*A 1 0*A 2 2 + A 0 1*A 1 2*A 2 0 +
  A 0 2*A 1 0*A 2 1 - A 0 2*A 1 1*A 2 0

def flat (x : Input) : Bool :=
  let A:=gram x.data
  decide ((∀ i,x.data i i=0) ∧ (∀ i j,x.data i j=x.data j i) ∧
    (∀ i,0≤A i i) ∧ (∀ i j,A i j ^ 2 ≤ A i i * A j j) ∧ det A=0)

def keeps (x : Input) (f : Label → Label) : Bool :=
  decide ((∃ i,x.data (f i) i≠0) ∧ (∀ i,x.mass (f i)=x.mass i) ∧
    ∀ i j,x.data (f i) (f j)=x.data i j)

def test (x : Input) : Bool := x.flat && nine.any x.keeps

variable (x : Input)

lemma gram_cast (a b : Idx) : gram x.squares a b = ((gram x.data a b : ℚ):ℝ) := by
  simp [gram,squares]

lemma flat_ok : x.flat=true ↔ Fits x.squares := by
  unfold flat
  dsimp only
  rw [decide_eq_true_eq]
  simp only [Fits,Matrix.det_fin_three,x.gram_cast,det,squares]
  norm_cast

lemma keeps_ok (f : Label → Label) :
    x.keeps f=true ↔ Preserves x.masses x.squares f := by
  simp only [keeps,decide_eq_true_eq,Preserves,masses,squares]
  norm_cast

theorem test_ok : x.test=true ↔ Accept x.masses x.squares := by
  simp only [test,Bool.and_eq_true,flat_ok,List.any_eq_true,keeps_ok,Accept]

end Input

end Compass
