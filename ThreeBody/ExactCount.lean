module

public import ThreeBody.CountDecision

/-! # Executable real-velocity counts at an input energy -/
@[expose] public section
open Real
namespace ThreeBody.Exact.Parameters
open ThreeBody.Sundman
variable {n : ℕ} (p : Parameters) {Q : Triple n}

/-- Use the energy of these input velocities, optionally adjusted by s. -/
def count (Q V : Triple n) (s : ℚ := 0) : Count :=
  if regular Q then
    decideCount (equalSides Q) (p.compareEnergy Q V (2*s) 0 == .lt)
      (decide (p.size V/2+s < 0)) (decide (p.size V/2+s = 0))
      (p.compareEnergy Q V (2*s) (41/25) != .lt)
      (p.compareEnergy Q V (2*s) 2 != .lt)
  else .outsideDomain

theorem count_correct (Q V : Triple n) (s : ℚ) (b : Space n) :
    p.CountMeaning Q b (p.level Q V s) (p.count Q V s) := by
  unfold count
  split
  next h =>
    apply p.count_rule h b
    · rw [beq_iff_eq,p.level_negative V s h]
    · have hx : (p.size V/2+s < 0) ↔ ((p.size V/2+s:ℚ):ℝ) < 0 := by norm_cast
      rw [decide_eq_true_eq,hx,← p.level_offset]
      constructor <;> intro hh <;> linarith only [hh]
    · rw [decide_eq_true_eq,← add_eq_zero_iff_eq_neg,p.level_offset]
      norm_cast
    · rw [bne_iff_ne,p.level_two V s h]
    rw [bne_iff_ne,p.level_above V s h]
  next h => exact mt (regular_iff Q).mpr h

/-- For a rational target the size comparison has a single root. -/
def fits (Q : Triple n) (e k : ℚ) : Bool :=
  !negative e 0 0 0 (k*p.gravity*p.weight) 0 0 0 (p.weight/p.size Q)

theorem fits_iff (e k : ℚ) (h : regular Q = true) :
    p.fits Q e k = true ↔ -(e:ℝ)*√(p.real.spread (embed Q)) ≤ k*kappa p.real := by
  have hi := Sundman.size_pos p.real (ordinary_triangle p.real ((regular_iff Q).mp h))
  have hw : 0 ≤ p.weight := by
    have hw' := (weight_pos p.real).le
    rw [← p.weight_cast] at hw'
    exact_mod_cast hw'
  rw [fits,Bool.not_eq_true',← Bool.not_eq_true,negative_iff _ _ _ _ _ le_rfl le_rfl le_rfl
    (div_nonneg hw (p.size_pos h).le),not_lt]
  push_cast
  rw [p.gravity_cast,p.weight_cast,p.size_cast,sqrt_div (weight_pos p.real).le]
  simp only [zero_mul,add_zero]
  rw [← mul_le_mul_iff_left₀ (sqrt_pos.mpr hi),zero_mul,add_mul,mul_assoc,
    div_mul_cancel₀ _ (sqrt_pos.mpr hi).ne',kappa]
  constructor <;> intro hf <;> linarith only [hf]

def bindingComparison (Q : Triple n) (e : ℚ) := p.compareEnergy Q 0 (-2*e) 0

theorem bindingComparison_correct (e : ℚ) (h : regular Q = true) :
    (p.bindingComparison Q e = .gt ↔ (e:ℝ) < -p.real.binding (embed Q)) ∧
    (p.bindingComparison Q e = .eq ↔ (e:ℝ) = -p.real.binding (embed Q)) := by
  have hzero : p.real.spread (embed (0 : Triple n)) = 0 := by
    rw [← p.size_cast]
    simp [size,relative,l,r,f,dot]
  unfold bindingComparison
  rw [(p.compare_correct 0 _ _ h).2.2,(p.compare_correct 0 _ _ h).2.1,Masses.energyOf,hzero]
  push_cast
  simp only [zero_mul,zero_div,add_zero]
  constructor <;> constructor <;> intro hc <;> linarith only [hc]

/-- Target a rational energy directly, without a reference velocity. -/
def countAt (Q : Triple n) (e : ℚ) : Count :=
  if regular Q then
    let b := p.bindingComparison Q e
    decideCount (equalSides Q) (decide (e < 0)) (b == .gt) (b == .eq)
      (p.fits Q e (41/50)) (p.fits Q e 1)
  else .outsideDomain

theorem countAt_correct (Q : Triple n) (e : ℚ) (b : Space n) :
    p.CountMeaning Q b e (p.countAt Q e) := by
  unfold countAt
  split
  next h =>
    apply p.count_rule h b
    · rw [decide_eq_true_eq]
      norm_cast
    · rw [beq_iff_eq,(p.bindingComparison_correct e h).1]
    · rw [beq_iff_eq,(p.bindingComparison_correct e h).2]
    · rw [p.fits_iff e _ h]
      norm_num
    have hi := Sundman.size_pos p.real (ordinary_triangle p.real ((regular_iff Q).mp h))
    simpa [neg_le,le_div_iff₀ (sqrt_pos.mpr hi)] using p.fits_iff e 1 h
  next h => exact mt (regular_iff Q).mpr h

end ThreeBody.Exact.Parameters
