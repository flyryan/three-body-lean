module

public import ThreeBody.SpaceFlyoutMeters

/-! # No loss from sampling the disk near the end of its diameter -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Partition

open Detect (positive positive_sound positive_eventual sqN val_square look vec_look)
open Tidal.Ejection (Journey journey)
open Tidal.BoundedPair (Outcome Report Signal)

variable {M : Masses} {e t u : ℝ} {z : ℝ → Phase} {D : Set ℝ}
  {Q V P Z : Triple3} {f : ℝ → Triple3} {s : System} {m n : ℕ}

lemma outcome_mono {g : ℝ → Triple3} (h : EqOn f g D) (i : Outcome D f) : Outcome D g := by
  obtain ⟨i',T,B,hB,hb⟩ := i
  refine ⟨(Depart.ejected_congr h).mp i',?_⟩
  obtain ⟨S,_,_,hd,_⟩ := i'
  refine ⟨max T S,B,hB,?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  rw [←h (hd h₂)]
  exact hb t h₁

lemma solution_congr (H : Start M Q V z) (ho : Sundman.ordinary Q)
    (A : MaximalFlight M Q V D f) :
    Outcome (lifetime M (M.energyOf Q V) z) (solution M Q V z) ↔ Outcome D f := by
  obtain ⟨he,hf⟩ := (H.maximal ho).unique A
  rw [←he]
  exact ⟨outcome_mono hf,outcome_mono hf.symm⟩

lemma succeeds_late (H : Start M Q V z) (ho : Sundman.ordinary Q)
    (A : MaximalFlight M Q V D f) (h : Outcome D f) :
    ∀ᶠ u : ℝ in atTop, Report M (M.energyOf Q V) (unpack (globe M (M.energyOf Q V) z u)) := by
  have hf := (solution_congr H ho A).mpr h
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((Tidal.BoundedPair.eventual_iff
    (journey (H.maximal ho))).mp hf)
  have ht := (hT T le_rfl).1
  rw [←H.motion.globe_range] at ht
  obtain ⟨u,rfl⟩ := ht
  filter_upwards [eventually_ge_atTop u] with v hv
  exact (Tidal.BoundedPair.globe_signal H.motion (M.center Q) (M.center V) v).mpr
    (hT _ (H.motion.globe_strict.monotone hv)).2

lemma observed_escape (H : Start M Q V z) (ho : Sundman.ordinary Q)
    (A : MaximalFlight M Q V D f)
    (h : Report M (M.energyOf Q V) (unpack (globe M (M.energyOf Q V) z u))) :
    Outcome D f := by
  have hi := (Tidal.BoundedPair.globe_signal H.motion (M.center Q) (M.center V) u).mp h
  exact (solution_congr H ho A).mp
    (hi.outcome (journey (H.maximal ho)) (Detect.globe_mem H.motion u))

theorem disk_late (H : Start M Q V z) (ho : Sundman.ordinary Q)
    (A : MaximalFlight M Q V D f) (h : Outcome D f) :
    ∀ᶠ m : ℕ in atTop,
      Report M (M.energyOf Q V) (unpack (diskPath M (M.energyOf Q V) z (Detect.cut m))) :=
  (Detect.reaches (width_pos _ _)).eventually (succeeds_late H ho A h)

end Partition
end Enclosures

end ThreeBody.Space
