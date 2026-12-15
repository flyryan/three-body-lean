module

public import ThreeBody.SpatialPassageFirstReading
public import ThreeBody.SpatialPassageBurrau

/-! # Repeated crossings of the speed interval 4 to 19 -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Seven (masses initial)
open Newton.Family (Box9)
open Newton.Radix (Ledger release)
open Newton.Burrau (terminal)

lemma first_terminal (cert : Ledger release terminal)
    (p : Nearby ((1/2^1200:ℚ):ℝ) Q V)
    (H : MaximalFlight masses Q V D f) :
    Reading allowance (f 72) (deriv f 72) 9 (35/100) := by
  have ha : Newton.At release D f := by
    have he : release = starting (1/(2:ℚ)^1200) := by
      change ({Newton.Burrau.launch with eq := 2*1/(2:ℚ)^1200, ev := 2*1/(2:ℚ)^1200} :
        Newton.Box) = _
      rw [mul_div_assoc]
      rfl
    rw [he]
    exact p.at_launch H
  have hq := (cert.flight H ha).1.close
  rw [Newton.Holds,show (terminal.time : ℝ) = 72 by norm_num [terminal]] at hq
  obtain ⟨hi,hx⟩ := cert.near H (p.at_launch H)
  obtain ⟨ht,hb⟩ := hi 72 (by norm_num)
  have he := ((H.flight.laws 72 ht).regular (hb.ordinary (by norm_num))).1.le.trans p.energy
  exact first_reading hx he hq.1 hq.2

/-- In every sufficiently late interval of one limiting period, all three
speeds fall below 4 together and all three rise above 19 together. -/
theorem first_triangle (cert : Ledger release terminal)
    (hp : Box9 (1/2^1200) Q initial) (hv : Box9 (1/2^1200) V 0) :
    ∃! f, Measured masses (1/2500) 4 19 Q V f := by
  obtain ⟨f,hw,hf⟩ := first_box cert hp hv
  have nr : Nearby ((1/2^1200:ℚ):ℝ) Q V :=
    ⟨Newton.Radix.witness_radius,by push_cast;exact hp,by push_cast;exact hv⟩
  obtain ⟨ht,hd⟩ := Detection.burrau_detection cert hp hv hw.maximal
  exact ⟨f,measured (by norm_num) nr.energy hw (hd.hyperbolic ht hw.maximal)
    (first_terminal cert nr hw.maximal) first_bands,fun _ h => hf _ h.toWitness⟩

end Tidal.Passage

end ThreeBody.Space
