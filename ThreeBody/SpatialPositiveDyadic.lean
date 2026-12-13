module

public import ThreeBody.SpatialPositiveSums

/-! # Binary search below a positive energy ceiling -/
@[expose] public section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Exact.Parameters
open ThreeBody.Space ThreeBody.Release

variable {p : Parameters} {Q V : Triple 3} {a b r T : ℚ} {n : ℕ}

/-- The lower endpoint of a binary search for energy clipped at u.
The upper endpoint is excluded by design. -/
def energyStep (p : Parameters) (Q V : Triple 3) (u : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 =>
    let lo := p.energyStep Q V u n
    let mid := lo+u/2^(n+1)
    if p.compareEnergy Q V (-2*mid) 0 = .lt then lo else mid

theorem energyStep_range (p : Parameters) (Q V : Triple 3) (hu : 0 < b) (n : ℕ) :
    0 ≤ p.energyStep Q V b n ∧ p.energyStep Q V b n + b/2^n ≤ b := by
  induction n with
  | zero => simp [energyStep]
  | succ n ih =>
    have hh : b/2^n = b/2^(n+1)+b/2^(n+1) := by rw [pow_succ]; ring
    have hp : 0 < b/2^(n+1) := by positivity
    rw [energyStep]
    split <;> constructor <;> linarith [ih.1,ih.2]

theorem energyStep_lt (p : Parameters) (Q V : Triple 3) (hu : 0 < b) (n : ℕ) :
    p.energyStep Q V b n < b :=
  (lt_add_of_pos_right _ (by positivity)).trans_le (p.energyStep_range Q V hu n).2

theorem energyStep_bounds (h : Sundman.ordinary (embed Q))
    (he : 0 ≤ p.real.energyOf (embed Q) (embed V)) (n : ℕ) :
    (p.energyStep Q V b n:ℝ) ≤ p.real.energyOf (embed Q) (embed V) ∧
    min (p.real.energyOf (embed Q) (embed V)) (b:ℝ) ≤ (p.energyStep Q V b n:ℝ)+b/2^n := by
  induction n with
  | zero => simpa [energyStep] using he
  | succ n ih =>
    rw [energyStep]
    have hh : (b:ℝ)/2^n = b/2^(n+1)+b/2^(n+1) := by rw [pow_succ]; ring
    have hm := p.energy_lower V (p.energyStep Q V b n + b/2^(n+1)) h
    split
    · next hc =>
        refine ⟨ih.1,(min_le_left _ _).trans ?_⟩
        have hh' := lt_of_not_ge (mt hm.mpr (not_not.mpr hc))
        push_cast at hh'
        exact hh'.le
    · next hc =>
        refine ⟨hm.mp hc,?_⟩
        push_cast
        linarith only [ih.2,hh]

end ThreeBody.Exact.Parameters
