module

public import Ridge.Chart

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K : ι → ℝ} {s r : ℝ} {a b c d i j u v : ι}


def layer (X Z : ι → ℝ) (r : ℝ) (i : ι) := X i-r*Z i

omit [Fintype ι] in
lemma Hit.constant (p : Hit X Y Z r s i j) : layer X Z r i = layer X Z r j := by
  unfold layer
  linear_combination p.line

omit [Fintype ι] in
lemma Hit.orientation (p : Hit X Y Z r s i j) :
    Z j - Z i = s*|Y j-Y i| ∨ Z i - Z j = s*|Y i-Y j| := by
  rcases p.side.lt_or_gt with u|v
  · left; rw [←p.flip.rate,abs_of_pos (sub_pos.mpr u)]
  right; rw [←p.rate,abs_of_pos (sub_pos.mpr v)]

omit [Fintype ι] in
lemma Peak.along' (p : Peak X Y Z r s) (u : Y i≠Y j)
    (x : Z j-Z i=s*|Y j-Y i|) : layer X Z r j ≤ layer X Z r i :=
  p.along u x

omit [Fintype ι] in
lemma Peak.part (p : Peak X Y Z r s) (u : Hit X Y Z r s i j)
    (l : Y i ≠ Y a) (k : Y a ≠ Y j)
    (e : |Y j-Y i|=|Y j-Y a|+|Y a-Y i|) (x : Z j-Z i=s*|Y j-Y i|) :
    layer X Z r i = layer X Z r a := by
  have h : Z a-Z i=s*|Y a-Y i| := by
    apply le_antisymm (p.slope l)
    rw [e,mul_add] at x
    linarith [p.slope k]
  have m : Z j-Z a=s*|Y j-Y a| := by rw [e,mul_add] at x;linarith
  exact le_antisymm ((le_of_eq u.constant).trans (p.along' k m)) (p.along' l h)

omit [Fintype ι] in
lemma Peak.cut (p : Peak X Y Z r s) (u : Hit X Y Z r s i j)
    (l : Y i < Y a) (k : Y a < Y j) : layer X Z r i = layer X Z r a := by
  have e : |Y j-Y i|=|Y j-Y a|+|Y a-Y i| := by
    rw [abs_of_pos (sub_pos.mpr (l.trans k)),abs_of_pos (sub_pos.mpr k),
      abs_of_pos (sub_pos.mpr l)];ring
  rcases u.orientation with b|b
  · exact p.part u l.ne k.ne e b
  apply u.constant.trans
  exact p.part u.flip k.ne' l.ne'
    (by rw [abs_sub_comm (Y i) (Y j),abs_sub_comm (Y i) (Y a),abs_sub_comm (Y a) (Y j),add_comm]; exact e) b

end Ridge
