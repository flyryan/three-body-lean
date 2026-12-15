module

public import ThreeBody.SpaceFlyoutStepsAttainment

/-! # The exact unattained infimum on the entire lower side -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Steps
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Pass
variable {u v w : Pass} (g : Curve φ)

variable (F : Sweep (φ k) k)

lemma versus_limit (n : ℕ) :
    g.tuned < tie g (atIndex n) final ∧ tie g (atIndex n) final < g.contact n := by
  rw [←final_center g,←nth_center g]
  exact tie_between g (show Before (atIndex n) final from trivial)

theorem declining (hk : k ≤ g.tuned) :
    StrictAnti (fun n => lengthAt F.f (F.date n)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact (exchange g (show Before (atIndex n) (atIndex (n+1)) from Nat.lt_succ_self n)
    F).2.2.mpr (hk.trans_lt ((g.above (n+1)).trans (interlace g n).1))

theorem floor (hk : k ≤ g.tuned) (ht : 0 ≤ t) :
    liminf (lengthAt F.f) atTop < lengthAt F.f t := by
  have h : ∀ u ≥ 0, final.distance F ≤ lengthAt F.f u := by
    intro u hu
    apply F.minimize (((final.value F).bounds.2).trans (by norm_num)) _ hu
    intro n
    exact ((exchange g (show Before (atIndex n) final from trivial) F).2.2.mpr
      (hk.trans_lt (versus_limit g n).1)).le
  apply lt_of_le_of_ne (h t ht)
  intro he
  exact (attained g F).mp ⟨t,ht,fun u hu => he.ge.trans (h u hu)⟩ |>.not_ge hk

theorem exact_inf (hk : k ≤ g.tuned) :
    IsGLB ((lengthAt F.f) '' (Ici 0)) (liminf (lengthAt F.f) atTop) := by
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    exact (floor g F hk ht).le
  intro y hy
  have := F.unbounded
  apply ge_of_tendsto F.minima_law.2.1
  filter_upwards [(eventually_ge_atTop (0:ℝ)).filter_mono Average.minima_top] with t ht
  exact hy ⟨t,ht,rfl⟩

theorem eventually_deeper (hk : g.tuned < k) :
    ∃ n, (∀ m ≥ n, lengthAt F.f (F.date m) < liminf (lengthAt F.f) atTop) ∧
      StrictMonoOn (fun m => lengthAt F.f (F.date m)) (Ici n) := by
  obtain ⟨n,hn⟩ := (g.accumulates.eventually (gt_mem_nhds hk)).exists
  refine ⟨n,fun m hm => ?_,?_⟩
  · exact (exchange g (show Before (atIndex m) final from trivial) F).1.mpr
      ((versus_limit g m).2.trans_le ((g.ordered.antitone hm).trans (le_of_lt hn)))
  intro m hm l _ hl
  exact (exchange g (show Before (atIndex m) (atIndex l) from hl) F).1.mpr
    ((after_cut g hl).trans_lt ((interlace g m).2.trans_le
      ((g.ordered.antitone hm).trans (le_of_lt hn))))

theorem strict_iff :
    (∀ t ≥ 0, liminf (lengthAt F.f) atTop < lengthAt F.f t) ↔ k ≤ g.tuned := by
  refine ⟨?_,fun hk _ ht => floor g F hk ht⟩
  intro H
  by_contra! h
  obtain ⟨n,hn,_⟩ := eventually_deeper g F h
  exact (hn n le_rfl).not_ge (H _ (F.date_pos n).le).le

end Tidal.Shooting.Steps

end ThreeBody.Space
