module

public import ThreeBody.SpaceFlyoutAllSamples

/-! # From computable initial data to single-observation and launch tests -/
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

open Detect (rowAt rowAt_ok rawRow_ok single_eq describes cut cut_in)
variable {X Y : Trio} {q : ℚ}

/-- The sign of the total energy is certified separately from the
four geometric comparisons. The initial positions are ordinary. -/
def inspect (s : System) (X Y : Trio) (hx : Ordinary X)
    (q : ℚ) (hq : |q| < 1) (n : ℕ) : Bool :=
  let E := memo (s.energy X Y hx)
  positive E.negate n &&
    observe s E (rowAt Circuit.prepared (s.initial X Y hx).input
      (describes s X Y hx).usable q hq n) n

def Result (s : System) (X Y : Trio) (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  s.physical.energyOf (points X) (points Y) < 0 ∧ Ejected D f

theorem inspect_sound {hx : Ordinary X} {hq : |q| < 1}
    (A : MaximalFlight s.physical (points X) (points Y) D f)
    (h : inspect s X Y hx q hq n = true) : Result s X Y D f := by
  simp only [inspect,memo_eq,Bool.and_eq_true] at h
  have hh := positive_sound h.1
  rw [Number.val_negate,s.val_energy,neg_pos] at hh
  have hu := (describes s X Y hx).usable
  obtain ⟨z,H,hd⟩ := describes s X Y hx
  have hr := rowAt_ok hd H.motion.series Circuit.prepared hu hq n
  have hp := observe_sound hr h.2
  rw [s.val_energy] at hp
  exact ⟨hh,observed_escape (u := expanded (width _ _) q) H hx hh A hp⟩

theorem inspect_complete (hx : Ordinary X) (A : MaximalFlight s.physical (points X) (points Y) D f)
    (h : Result s X Y D f) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, inspect s X Y hx (cut m) (cut_in m) n = true := by
  have hu := (describes s X Y hx).usable
  obtain ⟨z,H,hd⟩ := describes s X Y hx
  have hh : 0 < (s.energy X Y hx).negate.val := by
    rw [Number.val_negate,s.val_energy,neg_pos]
    exact h.1
  filter_upwards [disk_late H hx h.1 A h.2] with k hk
  have hv := H.motion.series
  have hr := rawRow_ok (hu.consistent Circuit.prepared (cut_in k))
    (Reading.computes hd hv (hu.ready Circuit.prepared) (cut_in k))
  have hp := hv.positive _ (Reading.interior (cut_in k))
  nth_rw 1 [←s.val_energy X Y hx] at hk
  filter_upwards [positive_eventual hh,observe_eventual hr hp hk] with n hn hw
  simp only [inspect,memo_eq,rowAt,single_eq,hn,Bool.true_and]
  exact hw

/-- The launch test avoids the power series entirely. -/
def initial (s : System) (X Y : Trio) (hx : Ordinary X) (n : ℕ) : Bool :=
  let E := memo (s.energy X Y hx)
  positive E.negate n && (measure s E X (look s Y)).pass n

theorem initial_sound {hx : Ordinary X} (A : MaximalFlight s.physical (points X) (points Y) D f)
    (h : initial s X Y hx n = true) : Result s X Y D f := by
  simp only [initial,memo_eq,Bool.and_eq_true] at h
  have hh := positive_sound h.1
  rw [Number.val_negate,s.val_energy,neg_pos] at hh
  have hi := (measure_iff _ _ _ _).mp (Scores.sound h.2)
  rw [s.val_energy,vec_look] at hi
  have ho : Sundman.ordinary (f 0) := by rw [A.position];exact hx
  have h₀ := A.flight.origin
  apply And.intro hh
  apply Tidal.Ejection.Signal.escape _ (journey A) (Tidal.Ejection.short_of_negative _ hh) h₀
  rw [←Tidal.Ejection.trial_signal hh (A.flight.laws _ h₀) ho,A.position,A.velocity.deriv]
  exact hi

end Depart
end Enclosures

end ThreeBody.Space
