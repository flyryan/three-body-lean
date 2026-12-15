module

public import ThreeBody.SpaceFlyoutTuneObservation

/-! # Certified readout from one finite series observation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Arithmetic Burrau
open Tidal.Shooting
open Tidal.Shooting.Tilt (mass initial base normal)
namespace Enclosures
namespace Tune
open Detect (cut cut_in)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {z : ℝ → Phase}
  {p k l e t s r : ℝ} {a : Number} {i j m n b : ℕ} {u : ℚ}
open Reading (Nonzero nonzero_iff positionRow velocityRow positionRow_ok velocityRow_ok
  rawBlock rawBlock_ok Usable)
variable {c : Block Number} {w : Sphere} {A : Row Number}

def Ready (b : ℕ) (p : Phase) := 0 < vol p ∧ Far b (pos mass p)
def Located (b : ℕ) (p : Phase) (u : ℚ) :=
  0 < vol p ∧ Ticket b (pos mass p) (vel mass p) u

def trial (b n : ℕ) (c : Block Number) :=
  if h : Detect.separated c n = true then
    measure b n (positionRow unit c) (velocityRow unit c (Detect.separated_sound h))
  else none

lemma trial_ok (h : trial b n c = some u) :
    Located b (phaseOf c) u := by
  unfold trial at h
  split at h
  next hh =>
    have ht := measure_ok h
    rw [positionRow_ok,velocityRow_ok,system_eq] at ht
    exact ⟨(nonzero_iff _).mp (Detect.separated_sound hh),ht⟩
  contradiction

lemma trial_complete (h : Ready b (phaseOf c)) :
    ∀ᶠ n in atTop, (trial b n c).isSome = true := by
  have hp := (nonzero_iff c).mpr h.1
  have hf : Far b (points (positionRow unit c)) := by
    rw [positionRow_ok,system_eq];exact h.2
  filter_upwards [Detect.separated_eventual hp,measure_complete (v:=velocityRow unit c hp) hf]
    with n hn hh
  rw [trial,dite_eq_left hn]
  exact hh

def read (b n : ℕ) (r : Row Number) :=
  if h : Detect.positive r.2.2 n = true then
    trial b n (rawBlock r (Detect.positive_sound h))
  else none

theorem read_ok (hr : RelRow Value A w) (h : read b n A = some u) :
    Located b (unpack w) u := by
  unfold read at h
  split at h
  · simpa only [rawBlock_ok hr] using trial_ok h
  contradiction

theorem read_complete (hr : RelRow Value A w) (hw : 0 < w.2.2)
    (h : Ready b (unpack w)) :
    ∀ᶠ n in atTop, (read b n A).isSome = true := by
  have hp : 0 < A.2.2.val := by rwa [show A.2.2.val = w.2.2 from hr.height]
  rw [← rawBlock_ok hr hp] at h
  filter_upwards [Detect.positive_eventual hp,trial_complete h] with n hn hm
  rw [read,dite_eq_left hn]
  exact hm

end Tune
end Enclosures

end ThreeBody.Space
