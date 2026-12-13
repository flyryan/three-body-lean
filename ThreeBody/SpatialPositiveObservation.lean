module

public import ThreeBody.SpatialPositiveFourth
public import ThreeBody.SpatialPositiveTest

/-! # One rational target time determined by the masses and starting positions -/
@[expose] public section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Release

variable {p : Parameters} {Q V : Triple 3} {a b r T : ℚ} {n : ℕ}

def squaredK (p : Parameters) : ℚ :=
  p.g^2 * (p.a*p.b+p.b*p.c+p.a*p.c)^3 / p.total

lemma squaredK_cast (p : Parameters) : (p.squaredK : ℝ) = (Sundman.kappa p.real)^2 := by
  rw [Spread.kappa_square,Spread.massSum,squaredK]
  push_cast
  rw [p.total_cast]
  rfl

def observation (p : Parameters) (Q : Triple 3) (bits : ℕ) : ℚ :=
  fourthAbove (4*(p.size Q)^3 / (81 * p.squaredK)) bits

lemma observation_spec (p : Parameters) (h : Sundman.ordinary (embed Q)) (n : ℕ) :
    0 < (p.observation Q n:ℝ) ∧
      4*(p.real.spread (embed Q))^3 ≤
        81*(Sundman.kappa p.real)^2 * (p.observation Q n:ℝ)^4 := by
  have h₀ : 0 < p.squaredK := by
    rw [← Rat.cast_pos (K := ℝ),squaredK_cast]
    exact pow_pos (Sundman.kappa_pos p.real) _
  have h₁ : 0 < p.size Q := by
    rw [← Rat.cast_pos (K := ℝ),size_cast]
    exact Sundman.size_pos _ h
  have hu := (fourth_bounds (by positivity :
     0 ≤ 4*(p.size Q)^3/(81*p.squaredK)) n).2
  have hh : 4*(p.size Q)^3 < 81*p.squaredK * (p.observation Q n)^4 := by
    rw [mul_comm (81*p.squaredK)]
    exact (div_lt_iff₀ (by positivity)).mp hu
  rw [←squaredK_cast,← size_cast]
  exact ⟨by rw [Rat.cast_pos]; exact fourthAbove_pos _ _, by exact_mod_cast hh.le⟩

/-- The single test time uses roots of integers and rational arithmetic.
A test with zero bits is already sufficient for the equivalence. -/
theorem observation_iff (hx : Sundman.ordinary (embed Q))
    (he : 0 ≤ p.real.energyOf (embed Q) (embed V))
    {D : Set ℝ} {f : ℝ → Triple3} (H : MaximalFlight p.real (embed Q) (embed V) D f) (n : ℕ) :
    (p.observation Q n:ℝ) ∈ D ↔ Ici 0 ⊆ D :=
  Horizon.PositiveTime.fourth_test hx he H (p.observation_spec hx n).1.le
    (p.observation_spec hx n).2

end ThreeBody.Exact.Parameters
