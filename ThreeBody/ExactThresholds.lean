module

public import ThreeBody.ExactRadial
public import ThreeBody.RadialEquality

/-! # Executable speed exclusions, including the exact radial boundary -/
@[expose] public section
open Real
namespace ThreeBody.Exact.Parameters
open ThreeBody.Sundman
variable {n : ℕ} (p : Parameters) {Q V : Triple n}

/-- At nonnegative energy a non-equilateral launch needs a strict
excess of inward speed above the radial reference. -/
def slow (Q V : Triple n) :=
  p.compareEnergy Q V (-(p.inward Q V)^2/p.size Q) 2 != .lt

theorem slow_iff (V : Triple n) (h : regular Q = true) :
    p.slow Q V = true ↔
      p.real.inward (embed Q) (embed V)^2 ≤
        2*p.real.energyOf (embed Q) (embed V)*p.real.spread (embed Q) +
          2*kappa p.real*√(p.real.spread (embed Q)) := by
  have hi := Sundman.size_pos p.real (ordinary_triangle p.real ((regular_iff Q).mp h))
  simp only [slow,bne_iff_ne,ne_eq,(p.compare_correct V _ _ h).1,not_lt]
  push_cast
  rw [p.inward_cast,p.size_cast,← mul_le_mul_iff_left₀ hi,zero_mul,add_mul,add_mul,
    div_mul_cancel₀ _ hi.ne']
  have eqn (a : ℝ) : a/√(p.real.spread (embed Q))*p.real.spread (embed Q) =
      a*√(p.real.spread (embed Q)) := by
    rw [div_mul_eq_mul_div,div_eq_iff (sqrt_pos.mpr hi).ne',mul_assoc,mul_self_sqrt hi.le]
  rw [eqn]
  constructor <;> intro ht <;> linarith only [ht]

theorem too_slow (h : regular Q = true) (hs : equalSides Q ≠ true)
    (he : p.energy Q V ≠ .lt) (hw : p.slow Q V = true) :
    ¬p.TotalCollision Q V := by
  exact exclude_boundary (not_lt.mp (mt (p.energy_correct V h).1.mpr he))
    (mt (equilateral_iff Q).mpr hs) ((p.slow_iff V h).mp hw)

theorem not_inward (h : regular Q = true) (he : p.energy Q V ≠ .lt)
    (hd : p.inward Q V ≤ 0) : ¬p.TotalCollision Q V := by
  apply exclude_outward (not_lt.mp (mt (p.energy_correct V h).1.mpr he))
  rw [← p.inward_cast]
  exact_mod_cast hd

/-- A non-equilateral direct approach must improve its shape. -/
theorem positive_gain (h : regular Q = true) (hs : equalSides Q ≠ true)
    (hf : p.Direct Q V) : 0 < gain Q V := by
  obtain ⟨t,H⟩ := hf
  have hh := H.shape_test ((regular_iff Q).mp h) (mt (equilateral_iff Q).mpr hs)
  rw [← gain_cast] at hh
  exact_mod_cast hh

/-- Required lower bound on the energy correction in the shape test.
Used only when the shape is improving. -/
def required (Q V : Triple n) :=
  p.light*(1-score Q)*p.inward Q V/(4*p.shapeRate Q V)-1

def shapeSlow (Q V : Triple n) :=
  decide (0 < p.required Q V) && (p.compareEnergy Q V 0 (-p.required Q V) == .lt)

theorem required_bound (h : regular Q = true) (hg : 0 < gain Q V)
    (hf : p.Direct Q V) :
    (p.required Q V:ℝ) ≤ p.real.shapeScale (embed Q) (embed V)-1 := by
  obtain ⟨t,H⟩ := hf
  have ht := H.quantitative
  have hq := (regular_iff Q).mp h
  have hp : 0 < p.real.shapeRate (embed Q) (embed V) := by
    rw [Masses.shapeRate,← gain_cast]
    exact div_pos (mul_pos p.real.factor_pos (by exact_mod_cast hg))
      (mul_pos (by norm_num) (Round.det_pos hq))
  have hs := lt_of_lt_of_le zero_lt_one (p.real.scale_ge (embed Q) (embed V))
  unfold required
  push_cast
  rw [p.light_cast,score_cast,p.inward_cast,p.shapeRate_cast,sub_le_sub_iff_right,
    div_le_iff₀ (by positivity)]
  unfold Round.coeff at ht
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ht
  linarith only [ht]

theorem shape_too_slow (h : regular Q = true) (hg : 0 < gain Q V)
    (hs : p.shapeSlow Q V = true) : ¬p.Direct Q V := by
  simp only [shapeSlow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    (p.compare_correct V _ _ h).1] at hs
  have hi := Sundman.size_pos p.real (ordinary_triangle p.real ((regular_iff Q).mp h))
  have hk := kappa_pos p.real
  obtain ⟨hj,hh⟩ := hs
  push_cast at hh
  intro H
  apply (p.required_bound h hg H).not_gt
  rw [Masses.shapeScale,add_sub_cancel_left,max_lt_iff]
  refine ⟨by exact_mod_cast hj,?_⟩
  rw [div_lt_iff₀ hk]
  rw [← mul_lt_mul_iff_left₀ (sqrt_pos.mpr hi),add_mul,div_mul_cancel₀ _ (sqrt_pos.mpr hi).ne',
    zero_mul] at hh
  linarith only [hh]

end ThreeBody.Exact.Parameters
