module

public import Sail.Answer

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K : ι → ℝ} {s r : ℝ} {a b c d i j u v : ι}


/-- A group of nonhorizontal chords with prescribed direction in the X,Z plane
and prescribed absolute rate of change of Z with height. -/
structure Hit (X Y Z : ι → ℝ) (r s : ℝ) (a b : ι) : Prop where
  height : Y a ≠ Y b
  side : Z a ≠ Z b
  line : X a-X b = r*(Z a-Z b)
  rate : |Z a-Z b| = s*|Y a-Y b|

omit [Fintype ι] in
lemma Hit.flip (p : Hit X Y Z r s a b) : Hit X Y Z r s b a :=
  ⟨p.height.symm,p.side.symm,by linear_combination -p.line,
    by rw [abs_sub_comm,abs_sub_comm (Y b),p.rate]⟩

/-- The combinatorial hypotheses abstracted from the direction equations. -/
structure Chart (X Y Z : ι → ℝ) : Prop where
  unique : ∀ i j,X i=X j → Y i=Y j → i=j
  uneven : ∃ i j,Y i ≠ Y j ∧ Z i ≠ Z j
  free : ∀ r : ℝ,∃ i j,X i-X j ≠ r*(Z i-Z j)
  seek : ∀ ⦃r s : ℝ⦄ ⦃i j⦄, Hit X Y Z r s i j → ∀ a,Y a≠0 →
    ∃ b, Hit X Y Z r s a b ∧ Y a*(Y b-Y a)<0
  radial : ∀ ⦃i j⦄,Y i≠Y j → Z i=Z j → ∀ a,Y a≠0 → ∃ b,Y a≠Y b ∧ Z a=Z b

/-- A lexicographic choice of an extremal group. -/
structure Peak (X Y Z : ι → ℝ) (r s : ℝ) : Prop where
  rate : 0<s
  chosen : ∃ i j, Hit X Y Z r s i j
  slope : ∀ ⦃i j⦄, Y i ≠ Y j → Z j - Z i ≤ s*|Y j-Y i|
  along : ∀ ⦃i j⦄, Y i ≠ Y j → Z j-Z i = s*|Y j-Y i| → X j - r*Z j ≤ X i - r*Z i

omit [Fintype ι] in
theorem hit (u : Y a ≠ Y b) (v : Z a ≠ Z b) :
    Hit X Y Z ((X a-X b)/(Z a-Z b)) (|Z a-Z b|/|Y a-Y b|) a b := by
  exact ⟨u,v,(div_mul_cancel₀ _ (sub_ne_zero.mpr v)).symm,
    (div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr u))).symm⟩

end Ridge
