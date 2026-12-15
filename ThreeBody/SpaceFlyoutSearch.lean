module

public import ThreeBody.SpaceFlyoutProbe

/-! # An executable semidecision from computable Cartesian starting data -/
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

variable {X Y : Trio} {m n : ℕ}

def lookAhead (s : System) (X Y : Trio) (hx : Ordinary X) (m n : ℕ) : Bool :=
  probe s Circuit.prepared (s.initial X Y hx).input (describes s X Y hx).usable
    (cut m) (cut_in m) n

theorem lookAhead_sound {hx : Ordinary X}
    (A : MaximalFlight s.physical (points X) (points Y) D f)
    (h : lookAhead s X Y hx m n = true) :
    Hyperbolic s.physical D f :=
  (describes s X Y hx).verified hx A h

theorem lookAhead_complete (hx : Ordinary X)
    (A : MaximalFlight s.physical (points X) (points Y) D f)
    (h : Hyperbolic s.physical D f) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, lookAhead s X Y hx m n = true :=
  (describes s X Y hx).late hx A h _ _

lemma immediate (A : MaximalFlight s.physical (points X) (points Y) D f)
    (h : snapshot s X Y n = true) : Hyperbolic s.physical D f := by
  have hh := snapshot_sound h
  rw [← A.position,← A.velocity.deriv] at hh
  exact hh.hyperbolic A.flight.origin A

/-- A single finite stage. The unpairing enumerates a time index and an
independent precision index. Existing favorable input can pass directly. -/
def stage (s : System) (X Y : Trio) (hx : Ordinary X) (i : ℕ) : Bool :=
  let p := Nat.unpair i
  let n := 32*(p.2+1)
  snapshot s X Y n || lookAhead s X Y hx (p.1+1) n

theorem stage_sound {hx : Ordinary X}
    (A : MaximalFlight s.physical (points X) (points Y) D f)
    (h : stage s X Y hx n = true) : Hyperbolic s.physical D f := by
  rw [stage] at h
  exact (Bool.or_eq_true_iff.mp h).elim (immediate A) (lookAhead_sound A)

/-- The precision needed to establish a strict inequality can depend on
the observation time. No uniform precision assumption is used. -/
theorem detects_iff (hx : Ordinary X)
    (A : MaximalFlight s.physical (points X) (points Y) D f) :
    Hyperbolic s.physical D f ↔ ∃ i, stage s X Y hx i = true := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := eventually_atTop.1 (lookAhead_complete hx A h)
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hm (m+1) (by omega))
    refine ⟨Nat.pair m n,?_⟩
    simp only [stage,Nat.unpair_pair,Bool.or_eq_true]
    exact Or.inr (hn _ (by omega))
  exact fun ⟨_,h⟩ => stage_sound A h

/-- A completely executable finite search, with a monotone success flag. -/
def through (s : System) (X Y : Trio) (hx : Ordinary X) (limit : ℕ) : Bool :=
  (List.range (limit+1)).any (stage s X Y hx)

theorem through_iff (s : System) (X Y : Trio) (hx : Ordinary X) (limit : ℕ) :
    through s X Y hx limit = true ↔ ∃ i ≤ limit, stage s X Y hx i = true := by
  simp only [through,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]

theorem search_iff (hx : Ordinary X)
    (A : MaximalFlight s.physical (points X) (points Y) D f) :
    Hyperbolic s.physical D f ↔ ∀ᶠ n : ℕ in atTop, through s X Y hx n = true := by
  rw [detects_iff hx A]
  constructor
  · rintro ⟨i,hi⟩
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (through_iff _ _ _ _ _).mpr ⟨i,hn,hi⟩
  intro h
  obtain ⟨_,hn⟩ := h.exists
  obtain ⟨i,_,hi⟩ := (through_iff _ _ _ _ _).mp hn
  exact ⟨i,hi⟩

end Detect
end Enclosures

end ThreeBody.Space
