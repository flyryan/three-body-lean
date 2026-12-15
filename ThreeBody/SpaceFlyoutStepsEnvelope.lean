module

public import ThreeBody.SpaceFlyoutStepsInfimum
public import ThreeBody.SpaceFlyoutShiftRounding

/-! # Stability of the full-future separation across changes of closest pass -/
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

def minimum (f : ℝ → Triple3) := sInf (lengthAt f '' Ici 0)

lemma glb (f : ℝ → Triple3) : IsGLB (lengthAt f '' Ici 0) (minimum f) := by
  apply isGLB_csInf
  · exact ⟨_,0,le_rfl,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact norm_nonneg _

lemma le_time (f : ℝ → Triple3) (ht : 0 ≤ t) : minimum f ≤ lengthAt f t :=
  (glb f).1 ⟨t,ht,rfl⟩

lemma equal_time (F : Sweep p k) (ht : 0 ≤ t) :
    lengthAt F.f t = minimum F.f ↔ Closest F t := by
  constructor
  · rintro h
    exact ⟨ht,fun u hu => h.trans_le (le_time _ hu)⟩
  intro h
  refine le_antisymm ((glb F.f).2 ?_) (le_time _ ht)
  rintro _ ⟨u,hu,rfl⟩
  exact h.2 _ hu

lemma le_pass (F : Sweep p k) (u : Pass) : minimum F.f ≤ u.distance F := by
  cases u with
  | atIndex n => exact le_time _ (F.date_pos n).le
  | final =>
    have := F.unbounded
    apply ge_of_tendsto F.minima_law.2.1
    filter_upwards [(eventually_ge_atTop (0:ℝ)).filter_mono Average.minima_top] with t ht
    exact le_time _ ht

theorem last_iff (F : Sweep (φ k) k) :
    minimum F.f = liminf (lengthAt F.f) atTop ↔ k ≤ g.tuned := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨n,hn,_⟩ := eventually_deeper g F hh
    exact (hn n le_rfl).not_ge (h.symm.trans_le (le_time _ (F.date_pos n).le))
  intro hh
  exact (glb F.f).unique (exact_inf g F hh)

include g

lemma min_pass (F : Sweep (φ k) k) : ∃ i : Pass, minimum F.f = i.distance F := by
  rcases le_or_gt k g.tuned with h|h
  · exact ⟨.final,(last_iff g F).mpr h⟩
  obtain ⟨n,hn⟩ := (slot_iff g).mpr h
  exact ⟨.atIndex n,((equal_time F (F.date_pos n).le).mpr ((at_date g F n).mpr hn)).symm⟩

lemma one_way (F : Sweep (φ a) a) (G : Sweep (φ b) b) :
    √(minimum F.f)-√(minimum G.f) ≤ 63/125*|a-b| := by
  obtain ⟨i,hi⟩ := min_pass g G
  rw [hi]
  exact (sub_le_sub (Real.sqrt_le_sqrt (le_pass F i)) (le_refl _)).trans
    ((le_abs_self _).trans (Shift.rounding i g F G))

/-- Global control holds even if the closest times differ by arbitrarily many
passes or there is no finite time attaining one or both infima. -/
theorem sensitivity (F : Sweep (φ a) a) (G : Sweep (φ b) b) :
    |√(minimum F.f)-√(minimum G.f)| ≤ 63/125*|a-b| := by
  have hl := one_way g G F
  rw [abs_sub_comm b a] at hl
  exact abs_le.mpr ⟨by linarith only [hl],one_way g F G⟩

end Tidal.Shooting.Steps

end ThreeBody.Space
