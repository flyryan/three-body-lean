module

public import ThreeBody.SliceGeometry
public import ThreeBody.UniformGain

/-! # Which snapshots come from a positive elapsed time? -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

namespace Family
variable (P : Family E M h)

open Hill Binary
variable [CompleteSpace E] {hh : 0 < h}

def moment (hh : 0 < h) (I : ℝ) (X : Domain E M h) := P.clock (X,P.selected hh I X)

lemma moment_mem (hh : 0 < h) (I : ℝ) (X : Domain E M h) :
    P.moment hh I X ∈ Icc 0 (P.T X) := P.clock_mem _

lemma level_eq (hh : 0 < h) (I : ℝ) (X : Domain E M h) :
    P.atLevel hh I X = distances (P.q X (P.moment hh I X)) := rfl

omit [CompleteSpace E] in
lemma start_size (X : Domain E M h) : P.size (X,0) = inertia M X.val := by
  rw [size,sample_start]

lemma end_size (X : Domain E M h) : P.size (X,1) = inertia M (firstMap X) := by
  rw [size,sample_end]

lemma start_case (hh : 0 < h) (hx : inertia M X.val ≤ I) : P.atLevel hh I X = X.val := by
  have he : P.selected hh I X = 0 := by
    apply (P.size_strict X).injective
    change P.size (X,P.selected hh I X) = P.size (X,0)
    rw [← P.start_size X] at hx
    rw [P.selected_size,clip,min_eq_right hx]
    exact max_eq_right ((P.size_strict X).antitone zero_le_one)
  rw [atLevel,he,P.sample_start]

def active (M : Masses) (h I : ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] := {X : Domain E M h | inertia M (firstMap X) < I}

include P in
lemma inside (X : Domain E M h) : inertia M (firstMap X) < inertia M X.val := by
  rw [← P.start_size X,← P.end_size X]
  exact P.size_strict X zero_lt_one

lemma genuine_level (hh : 0 < h) :
    genuine E (P.atLevel hh I X) ↔ X ∈ active M h I E := by
  have ht := P.moment_mem hh I X
  constructor
  · intro hg
    by_contra he
    have h₁ : I ≤ P.size (X,1) := by
      rw [P.end_size]
      exact le_of_not_gt he
    have heq : P.selected hh I X = 1 := by
      apply (P.size_strict X).injective
      change P.size (X,P.selected hh I X) = P.size (X,1)
      rw [P.selected_size,clip,max_eq_left ((min_le_left _ _).trans h₁)]
    have ha := hg.area
    rw [atLevel,heq,sample,clock_end] at ha
    exact (line_iff _).mp (P.path X).line ((real_iff _).mp ha)
  intro hx
  have he : P.moment hh I X < P.T X := by
    apply lt_of_le_of_ne ht.2
    intro he
    have hi : P.size (X,1) < I := by rw [P.end_size];exact hx
    have hg : P.size (X,1) < P.size (X,0) := P.size_strict X zero_lt_one
    have hu : P.size (X,1) < P.clip I X :=
      lt_of_lt_of_le (lt_min hi hg) (le_max_right _ _)
    rw [← P.level_size hh,level_eq,he] at hu
    have h₁ : P.size (X,1) = inertia M (distances (P.q X (P.T X))) := by
      rw [size,sample,clock_end]
    rw [h₁] at hu
    exact lt_irrefl _ hu
  exact ⟨_,(P.path X).rank _ ⟨ht.1,he⟩,rfl⟩

end Family

end Slice

end ThreeBody.Release
