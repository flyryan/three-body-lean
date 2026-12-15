module

public import ThreeBody.SpaceFlyoutSearch

/-! # Boolean recognition for all rational ordinary initial data -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Detect
open Tidal.Detection (Hyperbolic eventual_iff)
variable {M : Masses} {e t u : ℝ} {z : ℝ → Phase} {D : Set ℝ}
  {Q V P Z : Triple3} {f : ℝ → Triple3} {s : System}

variable {p : Problem} {m n : ℕ} {q : ℚ}

def launch (p : Problem) (n : ℕ) : Bool :=
  if h : p.Valid then snapshot (p.system h) (fromTrio p.X) (fromTrio p.V) n else false

/-- Finite probe with a user-chosen argument and precision. Invalid
inputs, an out-of-range argument or uncertain signs return false. -/
def inspectAt (p : Problem) (q : ℚ) (n : ℕ) : Bool :=
  if h : p.Valid then
    if hq : |q| < 1 then
      let s := p.system h
      let hx := p.ordinary h
      let hd := describes s (fromTrio p.X) (fromTrio p.V) hx
      probe s Circuit.prepared (s.initial (fromTrio p.X) (fromTrio p.V) hx).input hd.usable q hq n
    else false
  else false

def step (p : Problem) (n : ℕ) : Bool :=
  if h : p.Valid then
    stage (p.system h) (fromTrio p.X) (fromTrio p.V) (p.ordinary h) n
  else false

def search (p : Problem) (limit : ℕ) : Bool :=
  (List.range (limit+1)).any (step p)

/-- Invalid data can never create a witness. The physical claim is
interpreted on the maximal regularized trajectory. -/
theorem inspectAt_sound (h : inspectAt p q n = true) :
    ∃ hp : p.Valid, |q| < 1 ∧ ∀ D f, p.Flight hp D f → Hyperbolic (p.system hp).physical D f := by
  unfold inspectAt at h
  split at h
  next hp =>
    split at h
    next hq =>
      refine ⟨hp,hq,fun D f H => ?_⟩
      exact (describes (p.system hp) (fromTrio p.X) (fromTrio p.V) (p.ordinary hp)).verified
        (p.ordinary hp) (p.as_input hp H) h
    contradiction
  contradiction

theorem step_sound (h : step p n = true) :
    ∃ hp : p.Valid, ∀ D f, p.Flight hp D f → Hyperbolic (p.system hp).physical D f := by
  unfold step at h
  split at h
  next hp => exact ⟨hp,fun _ _ H => stage_sound (p.as_input hp H) h⟩
  contradiction

theorem search_sound (h : search p n = true) :
    ∃ hp : p.Valid, ∀ D f, p.Flight hp D f → Hyperbolic (p.system hp).physical D f := by
  obtain ⟨_,_,hs⟩ := List.any_eq_true.mp h
  exact step_sound hs

theorem detects (hp : p.Valid) (H : p.Flight hp D f) :
    Hyperbolic (p.system hp).physical D f ↔ ∃ n, step p n = true := by
  simp only [step,dite_eq_left hp]
  exact detects_iff (p.ordinary hp) (p.as_input hp H)

theorem finds (hp : p.Valid) (H : p.Flight hp D f) :
    Hyperbolic (p.system hp).physical D f ↔ ∀ᶠ n in atTop, search p n = true := by
  have hs : step p = stage (p.system hp) (fromTrio p.X) (fromTrio p.V) (p.ordinary hp) := by
    funext i
    rw [step,dite_eq_left hp]
  simp only [search,hs]
  exact search_iff (p.ordinary hp) (p.as_input hp H)

/-- A rational version with only explicit input data on the computational
side. No hypothesis about total angular momentum or energy is used. -/
theorem escape_search (p : Problem) :
    (∃ n, step p n = true) ↔ ∃ hp : p.Valid, ∃ D f,
      p.Flight hp D f ∧ Hyperbolic (p.system hp).physical D f := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨hp,hg⟩ := step_sound h
    obtain ⟨D,f,H⟩ := p.flight hp
    exact ⟨hp,D,f,H,hg D f H⟩
  rintro ⟨_,_,_,H,h⟩
  exact (detects _ H).mp h

end Detect
end Enclosures

end ThreeBody.Space
