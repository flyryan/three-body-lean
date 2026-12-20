import SpinEnergyFinal

/-! A rational unbounded sequence of eligible templates with rational lengths. -/
namespace Three.SpinRange
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField SpinEnergy ImpulseSpan Filter Topology
variable {m : Data} {K : Subfield ℝ} {d h w x u : ℝ} {k : ℕ}


def base (k : ℕ) := (k:ℝ)+1
def offset (k : ℕ) := 12 * base k * (8*base k-1) / (10*base k-1)
def slope (k : ℕ) := 5 - 1/base k
def template (k : ℕ) : State := (points (offset k),speeds)

theorem lower (k : ℕ) : 1 ≤ base k := by simp [base]

theorem grows (k : ℕ) : base k ≤ offset k := by
  have g := lower k
  rw [offset,le_div_iff₀ (by linarith : 0 < 10*base k - 1)]
  nlinarith

theorem large (k : ℕ) : 1 ≤ offset k := le_trans (lower k) (grows k)

theorem passes (m : Data) (k : ℕ) : ImpulseBridge.Eligible m (template k) :=
  ImpulseSpan.eligible m (le_trans (by norm_num) (large k))

theorem conic (k : ℕ) :
    (3*offset k-6)^2+(4*offset k)^2 = (6+slope k*offset k)^2 := by
  have f : 0 < base k := zero_lt_one.trans_le (lower k)
  have t : 0 < 10*base k-1 := by linarith [lower k]
  have b : (25 - slope k ^ 2) * offset k = 36 + 12*slope k := by
    rw [offset,←mul_div_assoc,div_eq_iff t.ne',slope]
    field_simp [f.ne']
    ring
  linear_combination (offset k) * b

theorem slope_pos (k : ℕ) : 0 < slope k := by
  have h : 1/base k ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le (lower k))).mpr
    (by linarith [lower k])
  rw [slope]
  linarith

end
end Three.SpinRange
