module

public import ThreeBody.SpatialTubeTail

/-! # Finite upper and lower bounds on the length of the neighborhood -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
variable (H : Curve φ) {N K : ℕ}

lemma tail_length (n : ℕ) (hr : 0 ≤ ρ) :
    volume.real (tail H ρ n) = H.contact n-H.tuned + 2*ρ := by
  unfold tail
  rw [Real.volume_real_Icc,max_eq_left (by linarith only [hr,H.above n])]
  ring

lemma window (x : ℝ) (hr : 0 ≤ ρ) :
    volume.real (Icc (x-ρ) (x+ρ)) = 2*ρ := by
  rw [Real.volume_real_Icc,max_eq_left (by linarith)]
  ring

lemma head_bound (N : ℕ) (hr : 0 ≤ ρ) :
    volume.real (head H ρ N) ≤ 2*ρ*N := by
  induction N with
  | zero => simp [head]
  | succ n ih =>
    rw [head]
    refine (measureReal_union_le ..).trans ?_
    rw [window _ hr,Nat.cast_succ]
    linarith

lemma head_exact (hr : 0 ≤ ρ) (hN : ∀ i < N, 2*ρ < Spacing.width H i) :
    volume.real (head H ρ N) = 2*ρ*N := by
  induction N with
  | zero => simp [head]
  | succ n ih =>
    have hn : ∀ i < n, 2*ρ < Spacing.width H i := fun i hi => hN i (by omega)
    have hd : Disjoint (head H ρ n) (Icc (H.contact n-ρ) (H.contact n+ρ)) := by
      refine disjoint_left.mpr ?_
      intro k hk ha
      exact (separate H hn le_rfl hk).not_ge ha.2
    rw [head,measureReal_union hd measurableSet_Icc (finite H (inside H ρ n))
      measure_Icc_lt_top.ne,ih hn,window _ hr,Nat.cast_succ]
    ring

lemma upper (N : ℕ) (hr : 0 ≤ ρ) :
    volume.real (tube H ρ) ≤ 2*ρ*(N+1:ℝ)+(H.contact N-H.tuned) := by
  have hf : volume (head H ρ N ∪ tail H ρ N) ≠ ⊤ :=
    measure_union_ne_top (finite H (inside H ρ N)) measure_Icc_lt_top.ne
  refine (measureReal_mono (cover H ρ N) hf).trans ((measureReal_union_le ..).trans ?_)
  rw [tail_length H N hr]
  linarith only [head_bound H N hr]

lemma lower (hr : 0 ≤ ρ) (h : N ≤ K)
    (hN : ∀ i < N, 2*ρ < Spacing.width H i) (hK : ∀ i ≥ K, Spacing.width H i ≤ 2*ρ) :
    2*ρ*(N+1:ℝ)+(H.contact K-H.tuned) ≤ volume.real (tube H ρ) := by
  have hd : Disjoint (head H ρ N) (tail H ρ K) := by
    refine disjoint_left.mpr ?_
    intro k hk ha
    exact (separate H hN h hk).not_ge ha.2
  refine le_trans ?_ (measureReal_mono (union_subset (inside H ρ N) (covered H hK))
    (finite H Subset.rfl))
  rw [measureReal_union hd measurableSet_Icc (finite H (inside H ρ N))
    measure_Icc_lt_top.ne,head_exact H hr hN,tail_length H K hr]
  exact le_of_eq (by ring)

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
