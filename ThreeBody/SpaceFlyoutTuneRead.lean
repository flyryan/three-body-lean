module

public import ThreeBody.SpaceFlyoutTuneProbe

/-! # A total executable routine for the limiting spin -/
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
variable {c : Number}

def attempt (a c : Number) (b i : ℕ) : Option ℚ :=
  let r := Nat.unpair i
  probe a c b r.1 (b+64*(r.2+1))

lemma available (ha : 1 ≤ a.val) (hc : |c.val| ≤ 1/100) (b : ℕ) :
    ∃ i, (attempt a c b i).isSome = true := by
  obtain ⟨m,hm⟩ := (probe_late ha hc b).exists
  obtain ⟨n,hn⟩ := eventually_atTop.mp hm
  refine ⟨Nat.pair m n,?_⟩
  simp only [attempt,Nat.unpair_pair]
  exact hn _ (by omega)

/-- Search over both variables. The proof of termination is erased. -/
def estimate (a c : Number) (ha : 1 ≤ a.val) (hc : |c.val| ≤ 1/100) (b : ℕ) : ℚ :=
  (attempt a c b (Nat.find (available ha hc b))).get (Nat.find_spec (available ha hc b))

theorem estimate_ok (ha : 1 ≤ a.val) (hc : |c.val| ≤ 1/100) :
    Approximates (estimate a c ha hc) (Slow.target a.val c.val) := by
  intro b
  have h := Nat.find_spec (available ha hc b)
  exact probe_ok ha hc (m:=(Nat.unpair (Nat.find (available ha hc b))).1)
    (n:=b+64*((Nat.unpair (Nat.find (available ha hc b))).2+1)) (Option.some_get h).symm

def result (a c : Number) (ha : 1 ≤ a.val) (hc : |c.val| ≤ 1/100) :=
  routine (estimate a c ha hc) ⟨_,estimate_ok ha hc⟩

theorem result_value (ha : 1 ≤ a.val) (hc : |c.val| ≤ 1/100) :
    (result a c ha hc).val = Slow.target a.val c.val :=
  routine_value (estimate_ok ha hc)

end Tune
end Enclosures

end ThreeBody.Space
