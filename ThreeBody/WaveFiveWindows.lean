module

public import ThreeBody.WaveFiveMotion
public import ThreeBody.WaveFiveCount

/-! # Measuring consecutive windows around the collision velocities -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Reduce.Five
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
variable {p q k l r t : ℝ} {n : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
variable {φ : ℝ → ℝ} (H : Curve φ)

/-- Closed velocity windows starting at pass m. -/
def windows (r : ℝ) (m : ℕ) : ℕ → Set ℝ
  | 0 => ∅
  | n+1 => windows r m n ∪ Icc (H.contact (m+n)-r) (H.contact (m+n)+r)

lemma measurable_windows (r : ℝ) (m n : ℕ) : MeasurableSet (windows H r m n) := by
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n ih => exact ih.union measurableSet_Icc

lemma finite_windows (r : ℝ) (m n : ℕ) : volume (windows H r m n) ≠ ⊤ := by
  induction n with
  | zero => simp [windows]
  | succ n ih => exact measure_union_ne_top ih measure_Icc_lt_top.ne

lemma window_iff (m n : ℕ) : k ∈ windows H r m n ↔
    ∃ i : ℕ, m ≤ i ∧ i < m+n ∧ |k-H.contact i| ≤ r := by
  induction n with
  | zero => simp [windows];intros;omega
  | succ n ih =>
    rw [windows,mem_union,ih,mem_Icc]
    constructor
    · rintro (⟨i,hi,h₁,hk⟩|⟨hl,hu⟩)
      · exact ⟨i,hi,by omega,hk⟩
      · exact ⟨m+n,by omega,by omega,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · rintro ⟨i,hi,h₁,hk⟩
      rcases (show i ≤ m+n by omega).eq_or_lt with h|h
      · subst i
        rw [abs_le] at hk
        exact Or.inr ⟨by linarith,by linarith⟩
      exact Or.inl ⟨i,hi,h,hk⟩

lemma length_upper (m n : ℕ) (hr : 0 ≤ r) :
    volume.real (windows H r m n) ≤ 2*r*n := by
  induction n with
  | zero => simp [windows]
  | succ n ih =>
    rw [windows]
    refine (measureReal_union_le ..).trans ?_
    rw [Slow.Tube.window _ hr,Nat.cast_succ]
    linarith

lemma length_exact (m n : ℕ) (hr : 0 ≤ r)
    (hs : ∀ i : ℕ, m ≤ i → i < m+n → 2*r < H.contact i-H.contact (i+1)) :
    volume.real (windows H r m n) = 2*r*n := by
  induction n with
  | zero => simp [windows]
  | succ n ih =>
    have hd : Disjoint (windows H r m n)
        (Icc (H.contact (m+n)-r) (H.contact (m+n)+r)) := by
      refine disjoint_left.mpr ?_
      intro k hk hh
      obtain ⟨i,h₁,h₂,h₃⟩ := (window_iff H m n).mp hk
      have hm := H.ordered.antitone (show i+1 ≤ m+n by omega)
      linarith only [(abs_le.mp h₃).1,hm,hh.2,hs i h₁ (by omega)]
    rw [windows,measureReal_union hd measurableSet_Icc (finite_windows H r m n)
      measure_Icc_lt_top.ne,ih (fun i h hi => hs i h (by omega)),Slow.Tube.window _ hr,Nat.cast_succ]
    ring

end Tidal.Shooting.Reduce.Five

end ThreeBody.Space
