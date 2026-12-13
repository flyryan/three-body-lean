module

public import ThreeBody.SpatialRange

/-! # The physical endpoint satisfies the hypotheses of the total-collision theorem -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Run
variable (H : Run M e z)
include H

lemma acts (ht : t ∈ lifetime M e z) (hc : Sundman.ordinary (orbit M e z t)) :
    HasDerivAt (orbit M e z) (speed M e z t) t ∧
    HasDerivAt (speed M e z) (M.accel (orbit M e z t)) t := by
  rw [inside ht] at hc ⊢
  exact ⟨(H.physical ht hc).1.congr_of_eventuallyEq (H.near ht),(H.physical ht hc).2⟩

lemma represented {g : Phase → ℝ} {f : Bodies E → Bodies E → ℝ}
    (hc : Continuous g) (hg : ∀ p, Valid M e p → 0 < vol p → f (pos M p) (vel M p) = g p)
    (ht : Ico 0 T ⊆ lifetime M e z) :
    Sundman.Extends T (orbit M e z) (fun t => f (orbit M e z t) (speed M e z t)) := by
  refine ⟨g ∘ z ∘ inverse M e z,fun t h =>
    (hc.continuousAt.comp (H.full.cont.continuousAt.comp (H.inverse_cont (ht h)))).continuousWithinAt,
    ?_⟩
  intro t h hu
  dsimp only
  rw [inside (ht h)] at hu ⊢
  exact (hg _ (H.valid _) ((H.ordinary _).mp hu)).symm

lemma conserved_extension (ht : Ico 0 T ⊆ lifetime M e z) :
    Sundman.Extends T (orbit M e z)
      (fun t => M.energyOf (orbit M e z t) (speed M e z t)) :=
  H.represented (g := fun _ => e) continuous_const (fun _ hp h => hp.energyOf h) ht

lemma radial_extension (ht : Ico 0 T ⊆ lifetime M e z) :
    Sundman.Extends T (orbit M e z)
      (fun t => M.relative (orbit M e z t) (speed M e z t)) :=
  H.represented radial_continuous (fun _ hp h => hp.radial_eq h) ht

lemma angular_extension (ht : Ico 0 T ⊆ lifetime M e z) (x y : E) :
    Sundman.Extends T (orbit M e z)
      (fun t => M.angular (orbit M e z t) (speed M e z t) x y) :=
  H.represented (f := fun q v => M.angular q v x y) (angular_continuous x y)
    (fun _ hp h => hp.angular_eq h x y) ht

theorem total (hb : BddAbove (lifetime M e z)) (hc : Clear z 0) :
    Sundman.Total M (tip M e z) (orbit M e z) (speed M e z) := by
  have ht := H.precedes
  have h₀ : Sundman.ordinary (orbit M e z 0) := by
    rw [H.starts.1]
    exact (H.valid 0).ordinary.mpr hc
  refine ⟨H.positive_tip hb,h₀,H.end_cont hb,?_,?_,?_,H.physical_start ht,
    fun _ h hg => (H.acts (ht (Ioo_subset_Ico_self h)) hg).1,
    fun _ h hg => (H.acts (ht (Ioo_subset_Ico_self h)) hg).2,
    H.conserved_extension ht,H.radial_extension ht,H.angular_extension ht⟩
  · rw [inside (at_zero M e z)] at h₀
    exact (H.speed_cont (at_zero M e z) h₀).continuousWithinAt
  · rw [H.end_zero hb]
    exact ⟨rfl,rfl⟩
  intro t h
  rw [inside (ht h)]
  exact H.positive t

theorem cannot_end (hc : Clear z 0)
    {x y : E} (h : M.angular (pos M (z 0)) (vel M (z 0)) x y ≠ 0) :
    ¬ BddAbove (lifetime M e z) := by
  intro hb
  have hh := (H.total hb hc).zero_angular x y
  rw [H.starts.1,H.starts.2] at hh
  exact h hh

end Run

end ThreeBody.Space
