module

public import ThreeBody.SpaceFlyoutWaveCompute

/-! # A verified interface for rational speed and energy data -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
structure Result where
  lo : ℚ
  hi : ℚ
  deriving Repr, Inhabited, BEq

def Result.contains (r : Result) (k : ℝ) := (r.lo:ℝ) ≤ k ∧ k ≤ (r.hi:ℝ)

def report (n : ℕ) (a : Ball) : Result := ⟨readQ n (lower a),readQ n (upper a)⟩

inductive Query
  | speed (p : ℚ)
  | energy (e : ℚ)
  deriving Repr, Inhabited

namespace Query

def valid : Query → Bool
  | .speed p => decide (1 ≤ p)
  | .energy e => decide (-(2/3) ≤ e)

def input (n : ℕ) : Query → Request
  | .speed p => .speed (point n p)
  | .energy e => .energy (point n e)

def Fits (d : Query) (p k : ℝ) : Prop :=
  Slow.selects p k ∧ match d with
    | .speed s => p = s
    | .energy a => Tilt.mass.energyOf Tilt.initial (Tilt.velocity p k) = a

def compute (d : Query) (n N rounds : ℕ) : Option Result :=
  if d.valid && (0 < n) then ((d.input n).answer n N rounds).map (report n) else none

variable {d : Query} {r : Result} {N i : ℕ}

lemma matches_input (h : d.Fits p k) (n : ℕ) : (d.input n).Matches n p k := by
  cases d with
  | speed s =>
    have hp : p = (s:ℝ) := h.2
    rw [hp];exact point_ok n s
  | energy e =>
    change Holds n (point n e) _
    have he : Tilt.mass.energyOf Tilt.initial (Tilt.velocity p k) = (e:ℝ) := h.2
    rw [he];exact point_ok n e

theorem unique (hv : d.valid = true) : ∃! y : ℝ × ℝ, d.Fits y.1 y.2 := by
  cases d with
  | energy e =>
    have he : -(2/3) ≤ e := of_decide_eq_true hv
    exact Slow.at_energy (e:=(e:ℝ)) (by simpa using (Rat.cast_le (K:=ℝ)).mpr he)
  | speed s =>
    have hs : 1 ≤ s := of_decide_eq_true hv
    obtain ⟨k,hk,hq⟩ := Slow.at_speed (p:=(s:ℝ)) (by exact_mod_cast hs)
    refine ⟨(s,k),⟨hk,rfl⟩,?_⟩
    rintro ⟨p,t⟩ h
    change Slow.selects p t ∧ p = (s:ℝ) at h
    obtain ⟨ht,rfl⟩ := h
    rw [hq _ ht]

/-- Success gives both existence and uniqueness of the selected physical
launch, and a bound for every such launch. -/
theorem compute_ok (hs : d.compute n N i = some r) :
    (∃! y : ℝ × ℝ, d.Fits y.1 y.2) ∧
    (∀ {p k : ℝ}, d.Fits p k → r.contains k) := by
  rw [compute] at hs
  split at hs
  next hv =>
    obtain ⟨hd,hn⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨unique hd,fun h => Request.interval h.1 (matches_input h n)
      (of_decide_eq_true hn) ha⟩
  contradiction

end Query

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space
