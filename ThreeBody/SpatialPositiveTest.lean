module

public import ThreeBody.SpatialPositiveSafety
public import ThreeBody.MassMargin

/-! # A single rational observation suffices to verify the entire future -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

namespace PositiveTime
open ThreeBody.Sundman.RadialSeries
open ThreeBody.Sundman (kappa kappa_pos)

variable {I J : ℝ} {n : ℕ} {X V₀ : Triple3} {D : Set ℝ} {f : ℝ → Triple3}

def limitTime (M : Masses) (X V : Triple3) :=
  radialTime (M.energyOf X V) (kappa M) (M.spread X)

/-- Nonnegative energy makes the entire forward domain equivalent
to reaching just one time calculated from the initial data. -/
theorem one_time (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (H : MaximalFlight M X V₀ D f) (ht : limitTime M X V₀ ≤ T) :
    T ∈ D ↔ Ici 0 ⊆ D := by
  obtain ⟨z,hz⟩ := start M X V₀ hx
  rw [(H.unique (hz.maximal hx)).1]
  apply criterion hz.motion he hz.regular
  rwa [inertia_start hz]

def upperTime (M : Masses) (X : Triple3) :=
  2 * Sundman.clock (M.spread X) / (3 * √(2*kappa M))

theorem limit_le (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀) :
    limitTime M X V₀ ≤ upperTime M X := by
  rcases he.eq_or_lt with h|h
  · rw [limitTime,← h]
    exact (parabolic_upper (kappa_pos M) (Sundman.size_pos M hx)).le
  exact (shorter h (kappa_pos M) (Sundman.size_pos M hx)).le

theorem fourth (hx : Sundman.ordinary X) :
    81*(kappa M)^2 * (upperTime M X)^4 = 4 * (M.spread X)^3 := by
  have hi := Sundman.size_pos M hx
  have hk := kappa_pos M
  unfold upperTime Sundman.clock
  rw [div_pow,mul_pow,mul_pow,mul_pow,
    show √(2*kappa M)^4 = (2*kappa M)^2 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,
      sq_sqrt (by positivity)],
    show √(M.spread X)^4 = (M.spread X)^2 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,
      sq_sqrt hi.le],
    show √(√(M.spread X))^4 = M.spread X by rw [show (4:ℕ)=2*2 by rfl,pow_mul,
      sq_sqrt (sqrt_nonneg _),sq_sqrt hi.le]]
  field_simp
  ring

theorem fourth_test (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (H : MaximalFlight M X V₀ D f) (ht : 0 ≤ T)
    (hu : 4*(M.spread X)^3 ≤ 81*(kappa M)^2 * T^4) :
    T ∈ D ↔ Ici 0 ⊆ D := by
  refine one_time hx he H ((limit_le hx he).trans ?_)
  have hp := kappa_pos M
  rw [← fourth (M := M) hx] at hu
  exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) ht
    (le_of_mul_le_mul_left hu (by positivity))

end PositiveTime

end Horizon

end ThreeBody.Space
