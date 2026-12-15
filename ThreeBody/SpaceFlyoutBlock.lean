module

public import ThreeBody.SpaceFlyoutMarks

/-! # A finite enclosure test that avoids the inner velocity -/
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

open Reading (edgeMomentum edgeMomentum_ok positionRow positionRow_ok rawBlock rawBlock_ok)
variable {a : Block Number} {H : Number}

def Outer (a : Block Number) :=
  0 < (normSq a.1.1).val ∧ 0 < (normSq a.1.2.2).val

lemma outer_iff (a : Block Number) :
    Outer a ↔ 0 < r₁ (phaseOf a) ∧ 0 < r₃ (phaseOf a) := by
  simp only [Outer,val_normSq]
  rfl

def available (a : Block Number) (n : ℕ) : Bool :=
  positive (normSq a.1.1) n && positive (normSq a.1.2.2) n

lemma available_sound (h : available a n = true) : Outer a := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨positive_sound hl,positive_sound hr⟩

lemma available_eventual (h : Outer a) : ∀ᶠ n in atTop, available a n = true := by
  filter_upwards [positive_eventual h.1,positive_eventual h.2] with n hl hr
  rw [available,hl,hr]
  rfl

/-- Only the two nonsingular edges incident to A are used.
The scale factor turns A's centered velocity into the observer velocity. -/
def survivor (s : System) (a : Block Number) (h : Outer a) : Point :=
  let x := memo3 (edgeMomentum a.1.1 a.2.1 h.1)
  let z := memo3 (edgeMomentum a.1.2.2 a.2.2.2 h.2)
  scaled s.total (scaled (s.a.recip s.ha) (diff3 z x))

theorem survivor_ok (s : System) (a : Block Number) (h : Outer a) :
    vec (survivor s a h) = s.physical.total • (vel s.physical (phaseOf a)).1 := by
  simp only [survivor,memo3_eq,vec_scaled,Number.val_recip,vec_diff3,edgeMomentum_ok,s.val_total]
  rfl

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

end Depart
end Enclosures

end ThreeBody.Space
