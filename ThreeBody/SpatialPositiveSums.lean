module

public import ThreeBody.SpatialPositiveSafety
public import ThreeBody.SpatialEnergyComparison

/-! # Exact partial sums for an inward launch -/
@[expose] public section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Release

variable {p : Parameters} {Q V : Triple 3} {a b r T : ℚ} {n : ℕ}

open Sundman.RadialSeries Horizon.PositiveTime

def clockSum : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 0
  | j+1, u, v => clockSum j u v + u*v^j*2/((2*(j:ℚ)+1)*(2*j+3))

def clockMin (n : ℕ) (a I d : ℚ) := clockSum n (I/d) (2*a*I/d^2)

def directed (T r : ℚ) := if 0 ≤ T then r else -r

lemma clockSum_cast (n : ℕ) (u v : ℚ) :
    (clockSum n u v : ℝ) = partialTime n u v := by
  induction n with
  | zero => simp [clockSum,partialTime]
  | succ j ih =>
    rw [clockSum,partialTime]
    push_cast
    rw [ih]

lemma clockMin_cast (n : ℕ) (a I d : ℚ) :
    (clockMin n a I d : ℝ) = initialLower n a I d := by
  rw [clockMin,clockSum_cast,initialLower]
  push_cast
  rfl

lemma directed_cast (T r : ℚ) : (directed T r : ℝ) = signedRate T r := by
  by_cases h : 0 ≤ T <;> simp [directed,signedRate,h]

theorem energy_lower (p : Parameters) (V : Triple 3) (a : ℚ)
    (h : Sundman.ordinary (embed Q)) :
    p.compareEnergy Q V (-2*a) 0 ≠ .lt ↔ (a:ℝ) ≤ p.real.energyOf (embed Q) (embed V) := by
  rw [Ne,(p.ordinary_compare V (-2*a) 0 h).1]
  push_cast
  rw [zero_mul,zero_div]
  constructor <;> intro ht <;> linarith

end ThreeBody.Exact.Parameters
