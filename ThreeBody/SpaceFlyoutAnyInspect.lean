module

public import ThreeBody.SpaceFlyoutMeasure
public import ThreeBody.SpaceFlyoutFuture

/-! # A certified stage on the initial coordinates or a rational disk point -/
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

open Detect (rowAt rowAt_ok rawRow_ok single_eq describes cut cut_in)
variable {X Y : Trio} {q : ℚ}

/-- All-energy test at an arbitrary interior disk parameter. -/
def inspect (s : System) (X Y : Trio) (hx : Ordinary X)
    (q : ℚ) (hq : |q| < 1) (n : ℕ) : Bool :=
  let E := memo (s.energy X Y hx)
  observe s E (rowAt Circuit.prepared (s.initial X Y hx).input
      (describes s X Y hx).usable q hq n) n

theorem inspect_sound {hx : Ordinary X} {hq : |q| < 1}
    (A : MaximalFlight s.physical (points X) (points Y) D f)
    (h : inspect s X Y hx q hq n = true) : Outcome D f := by
  simp only [inspect,memo_eq] at h
  have hu := (describes s X Y hx).usable
  obtain ⟨z,H,hd⟩ := describes s X Y hx
  have hr := rowAt_ok hd H.motion.series Circuit.prepared hu hq n
  have hp := observe_sound hr h
  rw [s.val_energy] at hp
  exact observed_escape (u := expanded (width _ _) q) H hx A hp

theorem inspect_complete (hx : Ordinary X) (A : MaximalFlight s.physical (points X) (points Y) D f)
    (h : Outcome D f) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, inspect s X Y hx (cut m) (cut_in m) n = true := by
  have hu := (describes s X Y hx).usable
  obtain ⟨z,H,hd⟩ := describes s X Y hx
  filter_upwards [disk_late H hx A h] with k hk
  have hv := H.motion.series
  have hr := rawRow_ok (hu.consistent Circuit.prepared (cut_in k))
    (Reading.computes hd hv (hu.ready Circuit.prepared) (cut_in k))
  have hp := hv.positive _ (Reading.interior (cut_in k))
  nth_rw 1 [←s.val_energy X Y hx] at hk
  filter_upwards [observe_eventual hr hp hk] with n hw
  simp only [inspect,memo_eq,rowAt,single_eq]
  exact hw

/-- The launch test avoids the power series entirely. -/
def initial (s : System) (X Y : Trio) (hx : Ordinary X) (n : ℕ) : Bool :=
  let E := memo (s.energy X Y hx)
  (measure s E X (look s Y)).pass n

theorem initial_sound {hx : Ordinary X} (A : MaximalFlight s.physical (points X) (points Y) D f)
    (h : initial s X Y hx n = true) : Outcome D f := by
  simp only [initial,memo_eq] at h
  have hi := (measure_iff _ _ _ _).mp (Scores.sound h)
  rw [s.val_energy,vec_look] at hi
  have ho : Sundman.ordinary (f 0) := by rw [A.position];exact hx
  have h₀ := A.flight.origin
  apply Tidal.BoundedPair.Signal.outcome _ (journey A) h₀
  rw [←Tidal.BoundedPair.trial_signal (A.flight.laws _ h₀) ho,A.position,A.velocity.deriv]
  exact hi

end Partition
end Enclosures

end ThreeBody.Space
