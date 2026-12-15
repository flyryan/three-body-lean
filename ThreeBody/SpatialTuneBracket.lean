module

public import ThreeBody.SpatialTuneSpectrum

/-! # Only adjacent collision launches are needed to compute the margin -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Curve
variable {φ : ℝ → ℝ} (H : Curve φ) {n m : ℕ}
include H

lemma below (hk : k ≤ H.tuned) : H.margin k = H.tuned-k := by
  obtain ⟨a,ha,he⟩ := H.nearest k
  have hh : H.tuned ≤ a := by
    rcases ha with he|⟨n,rfl⟩
    · exact le_of_eq (Eq.symm he)
    exact (H.above n).le
  have hl := H.margin_limit k
  rw [abs_of_nonpos (sub_nonpos.mpr hk)] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr (hk.trans hh))] at he
  linarith only [he,hl,hh]

lemma beyond (hk : H.contact 0 ≤ k) : H.margin k = k-H.contact 0 := by
  obtain ⟨a,ha,he⟩ := H.nearest k
  have hh : a ≤ H.contact 0 := by
    rcases ha with he|⟨n,rfl⟩
    · exact le_trans (le_of_eq he) (H.above 0).le
    exact H.ordered.antitone (Nat.zero_le n)
  have hl := H.margin_pass k 0
  rw [abs_of_nonneg (sub_nonneg.mpr hk)] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr (hh.trans hk))] at he
  linarith only [he,hl,hh]

theorem between (h₀ : H.contact (n+1) ≤ k) (h₁ : k ≤ H.contact n) :
    H.margin k = min (k-H.contact (n+1)) (H.contact n-k) := by
  apply le_antisymm
  · have hi := H.margin_pass k (n+1)
    have hj := H.margin_pass k n
    rw [abs_of_nonneg (sub_nonneg.mpr h₀)] at hi
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at hj
    exact le_min hi (by linarith only [hj])
  obtain ⟨a,ha,he⟩ := H.nearest k
  have hh : a ≤ H.contact (n+1) ∨ H.contact n ≤ a := by
    rcases ha with h|⟨m,rfl⟩
    · exact Or.inl ((le_of_eq h).trans (H.above (n+1)).le)
    rcases le_or_gt m n with h|h
    · exact Or.inr (H.ordered.antitone h)
    exact Or.inl (H.ordered.antitone h)
  rw [he]
  rcases hh with h|h
  · exact (min_le_left _ _).trans ((sub_le_sub_left h k).trans (le_abs_self _))
  apply (min_le_right _ _).trans
  rw [abs_sub_comm]
  exact (sub_le_sub_right h k).trans (le_abs_self _)

lemma bracket (hl : H.tuned < k) (hu : k < H.contact 0) :
    ∃ n, H.contact (n+1) < k ∧ k ≤ H.contact n := by
  have he : ∃ n, H.contact n < k := (H.accumulates.eventually (gt_mem_nhds hl)).exists
  have hh := Nat.find_spec he
  have hn : 0 < Nat.find he := by
    by_contra! h
    rw [show Nat.find he = 0 by omega] at hh
    exact hu.not_ge hh.le
  refine ⟨Nat.find he-1,by rwa [Nat.sub_add_cancel hn],?_⟩
  exact le_of_not_gt (Nat.find_min he (by omega))

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
