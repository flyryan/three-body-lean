module

public import ThreeBody.SpaceFlyoutInspect

/-! # Rational search for ejection with unrestricted internal contacts -/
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

open Detect (cut cut_in)
variable {X Y : Trio} {p : Problem} {q : ℚ}

/-- An order on time probes and precisions. Stage zero checks only
the release, so it does not require a power series. -/
def stage (s : System) (X Y : Trio) (hx : Ordinary X) (i : ℕ) : Bool :=
  let p := Nat.unpair i
  let n := 32*(p.2+1)
  initial s X Y hx n || (decide (0 < p.1) && inspect s X Y hx (cut p.1) (cut_in p.1) n)

theorem stage_sound {hx : Ordinary X}
    (A : MaximalFlight s.physical (points X) (points Y) D f)
    (h : stage s X Y hx n = true) : Result s X Y D f := by
  simp only [stage,Bool.or_eq_true,Bool.and_eq_true] at h
  exact h.elim (initial_sound A) (fun k => inspect_sound A k.2)

theorem detects_iff (hx : Ordinary X)
    (A : MaximalFlight s.physical (points X) (points Y) D f) :
    Result s X Y D f ↔ ∃ i, stage s X Y hx i = true := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := eventually_atTop.1 (inspect_complete hx A h)
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hm (m+1) (by omega))
    refine ⟨Nat.pair (m+1) n,?_⟩
    simp only [stage,Nat.unpair_pair,Bool.or_eq_true,Bool.and_eq_true]
    exact Or.inr ⟨decide_eq_true (by omega),hn _ (by omega)⟩
  exact fun ⟨_,h⟩ => stage_sound A h

def launch (p : Problem) (n : ℕ) : Bool :=
  if h : p.Valid then
    initial (p.system h) (fromTrio p.X) (fromTrio p.V) (p.ordinary h) n
  else false

def inspectAt (p : Problem) (q : ℚ) (n : ℕ) : Bool :=
  if h : p.Valid then
    if hq : |q| < 1 then
      inspect (p.system h) (fromTrio p.X) (fromTrio p.V) (p.ordinary h) q hq n
    else false
  else false

def step (p : Problem) (n : ℕ) : Bool :=
  if h : p.Valid then
    stage (p.system h) (fromTrio p.X) (fromTrio p.V) (p.ordinary h) n
  else false

def search (p : Problem) (limit : ℕ) : Bool :=
  (List.range (limit+1)).any (step p)

def Claim (p : Problem) (h : p.Valid) (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  Result (p.system h) (fromTrio p.X) (fromTrio p.V) D f

theorem launch_sound (h : launch p n = true) :
    ∃ hp : p.Valid, ∀ D f, p.Flight hp D f → Claim p hp D f := by
  unfold launch at h
  split at h
  next hp => exact ⟨hp,fun _ _ H => initial_sound (p.as_input hp H) h⟩
  contradiction

theorem inspectAt_sound (h : inspectAt p q n = true) :
    ∃ hp : p.Valid, |q| < 1 ∧ ∀ D f, p.Flight hp D f → Claim p hp D f := by
  unfold inspectAt at h
  split at h
  next hp =>
    split at h
    next hq => exact ⟨hp,hq,fun _ _ H => inspect_sound (p.as_input hp H) h⟩
    contradiction
  contradiction

theorem step_sound (h : step p n = true) :
    ∃ hp : p.Valid, ∀ D f, p.Flight hp D f → Claim p hp D f := by
  unfold step at h
  split at h
  next hp => exact ⟨hp,fun _ _ H => stage_sound (p.as_input hp H) h⟩
  contradiction

theorem search_sound (h : search p n = true) :
    ∃ hp : p.Valid, ∀ D f, p.Flight hp D f → Claim p hp D f := by
  obtain ⟨_,_,hs⟩ := List.any_eq_true.mp h
  exact step_sound hs

theorem detects (hp : p.Valid) (H : p.Flight hp D f) :
    Claim p hp D f ↔ ∃ n, step p n = true := by
  simp only [step,dite_eq_left hp]
  exact detects_iff (p.ordinary hp) (p.as_input hp H)

theorem finds (hp : p.Valid) (H : p.Flight hp D f) :
    Claim p hp D f ↔ ∀ᶠ n in atTop, search p n = true := by
  rw [detects hp H]
  simp only [search,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,hi⟩
    filter_upwards [eventually_ge_atTop i] with n hn
    exact ⟨i,hn,hi⟩
  intro h
  obtain ⟨_,i,_,hi⟩ := h.exists
  exact ⟨i,hi⟩

/-- Recognition from rational input of negative total energy together
with linear separation of A from both other bodies. No further
condition on binary collisions in either direction of time. -/
theorem ejection_search (p : Problem) :
    (∃ n, step p n = true) ↔ ∃ hp : p.Valid, ∃ D f,
      p.Flight hp D f ∧ (p.system hp).physical.energyOf
        (points (fromTrio p.X)) (points (fromTrio p.V)) < 0 ∧ Ejected D f := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨hp,hg⟩ := step_sound h
    obtain ⟨D,f,H⟩ := p.flight hp
    exact ⟨hp,D,f,H,hg D f H⟩
  rintro ⟨_,_,_,H,h⟩
  exact (detects _ H).mp h

end Depart
end Enclosures

end ThreeBody.Space
