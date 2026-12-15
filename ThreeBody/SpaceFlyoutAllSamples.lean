module

public import ThreeBody.SpaceFlyoutBlock

/-! # The cofinal observation schedule works even if a sample is a collision -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Depart

open Detect (positive positive_sound positive_eventual sqN val_square look vec_look)
open Tidal.Ejection (Ejected Report Signal Journey journey)

variable {M : Masses} {e t u : ℝ} {z : ℝ → Phase} {D : Set ℝ}
  {Q V P Z : Triple3} {f : ℝ → Triple3} {s : System} {m n : ℕ}

open Tidal.Ejection (scale short_of_negative)

lemma ejected_congr {g : ℝ → Triple3} (h : EqOn f g D) :
    Ejected D f ↔ Ejected D g := by
  unfold Ejected
  refine exists_congr fun T => exists_congr fun c => ?_
  exact ⟨fun ⟨hc,ht,hf⟩ => ⟨hc,ht,fun t ha => by rw [←h (ht ha)]; exact hf t ha⟩,
    fun ⟨hc,ht,hg⟩ => ⟨hc,ht,fun t ha => by rw [h (ht ha)]; exact hg t ha⟩⟩

lemma solution_congr (H : Start M Q V z) (ho : Sundman.ordinary Q)
    (A : MaximalFlight M Q V D f) :
    Ejected (lifetime M (M.energyOf Q V) z) (solution M Q V z) ↔ Ejected D f := by
  obtain ⟨he,hf⟩ := (H.maximal ho).unique A
  rw [←he]
  exact ejected_congr hf

lemma succeeds_late (H : Start M Q V z) (ho : Sundman.ordinary Q) (he : M.energyOf Q V < 0)
    (A : MaximalFlight M Q V D f) (h : Ejected D f) :
    ∀ᶠ u : ℝ in atTop, Report M (M.energyOf Q V) (unpack (globe M (M.energyOf Q V) z u)) := by
  have hf := (solution_congr H ho A).mpr h
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((Tidal.Ejection.eventual_iff
    (journey (H.maximal ho)) (short_of_negative M he)).mp hf)
  have ht := (hT T le_rfl).1
  rw [←H.motion.globe_range] at ht
  obtain ⟨u,rfl⟩ := ht
  filter_upwards [eventually_ge_atTop u] with v hv
  exact (Tidal.Ejection.globe_signal H.motion he (M.center Q) (M.center V) v).mpr
    (hT _ (H.motion.globe_strict.monotone hv)).2

lemma observed_escape (H : Start M Q V z) (ho : Sundman.ordinary Q) (he : M.energyOf Q V < 0)
    (A : MaximalFlight M Q V D f)
    (h : Report M (M.energyOf Q V) (unpack (globe M (M.energyOf Q V) z u))) :
    Ejected D f := by
  have hi := (Tidal.Ejection.globe_signal H.motion he (M.center Q) (M.center V) u).mp h
  exact (solution_congr H ho A).mp
    (hi.escape (journey (H.maximal ho)) (short_of_negative M he) (Detect.globe_mem H.motion u))

theorem disk_late (H : Start M Q V z) (ho : Sundman.ordinary Q) (he : M.energyOf Q V < 0)
    (A : MaximalFlight M Q V D f) (h : Ejected D f) :
    ∀ᶠ m : ℕ in atTop,
      Report M (M.energyOf Q V) (unpack (diskPath M (M.energyOf Q V) z (Detect.cut m))) :=
  (Detect.reaches (width_pos _ _)).eventually (succeeds_late H ho he A h)

end Depart
end Enclosures

end ThreeBody.Space
