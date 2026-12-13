module

public import ThreeBody.SpatialSelectedVisits

/-! # Summing exact time intervals by observation window and by pair -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

open MeasureTheory

variable {F : ℝ → Triple3} {s e : ℝ} {ms : List Report} {ws : Fin ms.length → Surface.Ports}
  {arr τ dep : Fin ms.length → ℝ}

def BetweenTicks {n : ℕ} (w : Fin n → Surface.Ports) (K : Finset (Fin n)) (u r : ℕ) :=
  K.Nonempty ∧ ((u:ℚ)-r)/10^34 ≤ (∑ i ∈ K, ((w i).c-(w i).b)) ∧
    (∑ i ∈ K, ((w i).d-(w i).a)) ≤ ((u:ℚ)+r)/10^34

instance {n : ℕ} (w : Fin n → Surface.Ports) (K : Finset (Fin n)) (u r : ℕ) :
    Decidable (BetweenTicks w K u r) := by unfold BetweenTicks; infer_instance

def NearTicks (t : ℝ) (u r : ℕ) := |t - (u:ℝ)/10^34| < (r:ℝ)/10^34

theorem enclose (hp : Surface.Profile F s e ms ws arr τ dep)
    {K : Finset (Fin ms.length)} {u r : ℕ} (hb : BetweenTicks ws K u r) :
    NearTicks (volume.real (pieces arr dep K)) u r := by
  have hl := (Rat.cast_le (K := ℝ)).mpr hb.2.1
  have hu := (Rat.cast_le (K := ℝ)).mpr hb.2.2
  push_cast at hl hu
  have h₁ := hl.trans_lt (Finset.sum_lt_sum_of_nonempty (g := fun i => dep i - arr i)
    hb.1 (fun i _ => sub_lt_sub (hp.exits i).1 (hp.entries i).2))
  have h₂ := lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty (f := fun i => dep i - arr i)
    hb.1 (fun i _ => sub_lt_sub (hp.exits i).2 (hp.entries i).1)) hu
  rw [NearTicks,measure_pieces hp,abs_lt]
  constructor <;> linarith only [h₁,h₂]

def by12 := Finset.univ.filter fun i : Fin 27 => i.val < 7
def by24 := Finset.univ.filter fun i : Fin 27 => i.val < 13

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem stops12 : EndsBy clock49 by12 12 := by unfold EndsBy; decide +kernel
theorem stops24 : EndsBy clock49 by24 24 := by unfold EndsBy; decide +kernel

theorem total12 : BetweenTicks clock49 by12 12144905753295148504079007408944439 14 := by decide +kernel

theorem total24 : BetweenTicks clock49 by24 24600281350503520694270490654046503 26 := by decide +kernel

def onlyAC : Finset (Fin 27) := indices twentySeven .ac
def onlyBC : Finset (Fin 27) := indices twentySeven .bc

theorem totalAC : BetweenTicks clock49 onlyAC
    31338199546985701201752084087395922 30 := by decide +kernel

theorem totalBC : BetweenTicks clock49 onlyBC
    21021029255038548407926683210834649 24 := by decide +kernel

end Newton.Extended

end ThreeBody.Space
