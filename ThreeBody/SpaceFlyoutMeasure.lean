module

public import ThreeBody.SpaceFlyoutMeters

/-! # Observing the exterior motion on a single evaluated row -/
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

open Reading (positionRow positionRow_ok rawBlock rawBlock_ok)
open Depart (available available_sound available_eventual outer_iff survivor survivor_ok)
variable {a : Block Number} {H : Number}

def trial (s : System) (H : Number) (a : Block Number) (n : ℕ) : Bool :=
  if h : available a n = true then
    (measure s H (positionRow s a) (survivor s a (available_sound h))).pass n
  else false

theorem trial_sound (h : trial s H a n = true) :
    Report s.physical H.val (phaseOf a) := by
  unfold trial at h
  split at h
  next hg =>
    have hh := (measure_iff _ _ _ _).mp (Scores.sound h)
    rw [positionRow_ok,survivor_ok] at hh
    obtain ⟨h₁,h₃⟩ := (outer_iff a).mp (available_sound hg)
    exact ⟨h₁,h₃,hh⟩
  contradiction

theorem trial_eventual (h : Report s.physical H.val (phaseOf a)) :
    ∀ᶠ n in atTop, trial s H a n = true := by
  have hp := (outer_iff a).mpr ⟨h.1,h.2.1⟩
  have hm : (measure s H (positionRow s a) (survivor s a hp)).Positive := by
    rw [measure_iff,positionRow_ok,survivor_ok]
    exact h.2.2
  filter_upwards [available_eventual hp,Scores.eventual hm] with n hn ha
  rw [trial,dite_eq_left hn]
  exact ha

def observe (s : System) (H : Number) (r : Row Number) (n : ℕ) : Bool :=
  if h : positive r.2.2 n = true then trial s H (rawBlock r (positive_sound h)) n
  else false

theorem observe_sound {r : Row Number} {w : Sphere} (hr : RelRow Value r w)
    (h : observe s H r n = true) : Report s.physical H.val (unpack w) := by
  unfold observe at h
  split at h
  · simpa only [rawBlock_ok hr] using trial_sound h
  contradiction

theorem observe_eventual {r : Row Number} {w : Sphere} (hr : RelRow Value r w)
    (hw : 0 < w.2.2) (h : Report s.physical H.val (unpack w)) :
    ∀ᶠ n in atTop, observe s H r n = true := by
  have hp : 0 < r.2.2.val := by rw [show r.2.2.val = w.2.2 from hr.height]; exact hw
  have hm : Report s.physical H.val (phaseOf (rawBlock r hp)) := by rw [rawBlock_ok hr];exact h
  filter_upwards [positive_eventual hp,trial_eventual hm] with n hn ha
  rw [observe,dite_eq_left hn]
  exact ha

end Partition
end Enclosures

end ThreeBody.Space
