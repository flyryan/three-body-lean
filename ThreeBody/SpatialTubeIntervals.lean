module

public import ThreeBody.SpatialSpacingResults
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Intervals around the collision velocities -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
variable (H : Curve φ)

/-- Closed radius-ρ neighborhood of every collision velocity and their limit. -/
def tube (ρ : ℝ) : Set ℝ := {k | H.margin k ≤ ρ}

def head (ρ : ℝ) : ℕ → Set ℝ
  | 0 => ∅
  | n+1 => head ρ n ∪ Icc (H.contact n-ρ) (H.contact n+ρ)

def tail (ρ : ℝ) (n : ℕ) := Icc (H.tuned-ρ) (H.contact n+ρ)

lemma head_iff {n : ℕ} :
    k ∈ head H ρ n ↔ ∃ i < n, |k-H.contact i| ≤ ρ := by
  induction n with
  | zero => simp [head]
  | succ n ih =>
    rw [head,mem_union,ih,mem_Icc]
    constructor
    · rintro (⟨i,h,hk⟩|⟨hl,hu⟩)
      · exact ⟨i,by omega,hk⟩
      · exact ⟨n,by omega,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · rintro ⟨i,hi,hk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
      · exact Or.inl ⟨i,h,hk⟩
      rw [abs_le] at hk
      exact Or.inr ⟨by linarith,by linarith⟩

lemma finite {A : Set ℝ} (h : A ⊆ tube H ρ) : volume A ≠ ⊤ := by
  have ht : A ⊆ Icc (H.tuned-ρ) (H.contact 0+ρ) := by
    intro k hk
    have ha : H.margin k ≤ ρ := h hk
    obtain ⟨x,hx,he⟩ := H.nearest k
    rw [he,abs_le] at ha
    rcases hx with rfl|⟨m,rfl⟩
    · have hm := H.above 0
      constructor <;> linarith
    have hm := H.above m
    have hn := H.ordered.antitone (Nat.zero_le m)
    constructor <;> linarith
  exact ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono ht)

lemma inside (ρ : ℝ) (n : ℕ) : head H ρ n ⊆ tube H ρ := by
  intro k hk
  obtain ⟨i,_,hi⟩ := (head_iff H).mp hk
  exact (H.margin_pass k i).trans hi

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
