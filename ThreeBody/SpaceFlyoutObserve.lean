module

public import ThreeBody.SpaceFlyoutReadback

/-! # Rejecting uncertain observations and all singular states -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Detect

open Reading (Nonzero nonzero_iff positionRow velocityRow positionRow_ok velocityRow_ok rawBlock rawBlock_ok)

variable {a : Block Number} {s : System} {n : ℕ}

def separated (a : Block Number) (n : ℕ) : Bool :=
  positive (normSq a.1.1) n && positive (normSq a.1.2.1) n && positive (normSq a.1.2.2) n

theorem separated_sound (h : separated a n = true) : Nonzero a := by
  simp only [separated,Bool.and_eq_true] at h
  exact ⟨positive_sound h.1.1,positive_sound h.1.2,positive_sound h.2⟩

lemma separated_eventual (h : Nonzero a) : ∀ᶠ n in atTop, separated a n = true := by
  filter_upwards [positive_eventual h.1,positive_eventual h.2.1,positive_eventual h.2.2]
    with n h₁ h₂ h₃
  simp only [separated,h₁,h₂,h₃,Bool.and_self]

/-- No reciprocal of a singular radius is formed. -/
def trial (s : System) (a : Block Number) (n : ℕ) : Bool :=
  if h : separated a n = true then
    snapshot s (positionRow s a) (velocityRow s a (separated_sound h)) n
  else false

def Seen (s : System) (p : Phase) : Prop :=
  0 < vol p ∧ Tidal.Detection.Test s.physical (pos s.physical p) (vel s.physical p)

theorem trial_sound (h : trial s a n = true) : Seen s (phaseOf a) := by
  unfold trial at h
  split at h
  next hg =>
    have hh := snapshot_sound h
    rw [positionRow_ok,velocityRow_ok] at hh
    exact ⟨(nonzero_iff a).mp (separated_sound hg),hh⟩
  contradiction

theorem trial_eventual (h : Seen s (phaseOf a)) : ∀ᶠ n in atTop, trial s a n = true := by
  have hp := (nonzero_iff a).mpr h.1
  have hm : Tidal.Detection.Test s.physical (points (positionRow s a)) (points (velocityRow s a hp)) := by
    rw [positionRow_ok,velocityRow_ok]
    exact h.2
  filter_upwards [separated_eventual hp,snapshot_eventual hm] with n hn ha
  rw [trial,dite_eq_left hn]
  exact ha

def observe (s : System) (r : Row Number) (n : ℕ) : Bool :=
  if h : positive r.2.2 n = true then trial s (rawBlock r (positive_sound h)) n
  else false

theorem observe_sound {r : Row Number} {w : Sphere} (hr : RelRow Value r w)
    (h : observe s r n = true) : Seen s (unpack w) := by
  unfold observe at h
  split at h
  · simpa only [rawBlock_ok hr] using trial_sound h
  contradiction

theorem observe_eventual {r : Row Number} {w : Sphere} (hr : RelRow Value r w)
    (hw : 0 < w.2.2) (h : Seen s (unpack w)) :
    ∀ᶠ n in atTop, observe s r n = true := by
  have hp : 0 < r.2.2.val := by rwa [show r.2.2.val = w.2.2 from hr.height]
  rw [← rawBlock_ok hr hp] at h
  filter_upwards [positive_eventual hp,trial_eventual h] with n hn hm
  rw [observe,dite_eq_left hn]
  exact hm

end Detect
end Enclosures

end ThreeBody.Space
