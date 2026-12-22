import ExitWeightsFinal

/-! Linear readings of the scale and clock on the leading line. -/
namespace Three.ExitSensor
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}


structure Dual (v q : Point) (A B : Observe) : Prop where
  along : A v = 0
  offset : A q = 1
  clock : B v = 1
  base : B q = 0

lemma unit (p : Scalene v) (i : Edge) : moment v i v = 1 := by
  change speed v i / speed v i = 1
  exact div_self (p.positive i).ne'

theorem exists_dual (p : Scalene v) (m : Data) (d : δ ≠ 0) :
    ∃ A B : Observe, Dual v (offset m v δ) A B := by
  let q := offset m v δ
  obtain ⟨i,u⟩ := not_forall.mp (ExitLine.not_all p m d (center v q .x))
  have n : center v q i - center v q .x ≠ 0 := sub_ne_zero.mpr u
  let A := (center v q i - center v q .x)⁻¹ • (moment v i - moment v .x)
  have a : A v = 0 := by
    simp only [A, LinearMap.smul_apply, LinearMap.sub_apply, unit p, sub_self, smul_zero]
  have b : A q = 1 := inv_mul_cancel₀ n
  refine ⟨A, moment v .x - center v q .x • A, a, b, ?_, ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, unit p, a, smul_zero, sub_zero]
  change center v q .x - center v q .x * A q = 0
  rw [b, mul_one, sub_self]

lemma height_zero (v q : Point) :
    ExitColumn.height v q v = 0 ∧ ExitColumn.height v q q = 0 := by
  change vol (speed v) (ExitPlane.slope v q) (speed v) = 0 ∧
    vol (speed v) (ExitPlane.slope v q) (cov v q) = 0
  simp only [vol, weigh, blade, ExitPlane.slope]
  constructor <;> ring

theorem reference {A B : Observe} (u : Dual v q A B) (s : ℝ) :
    A (ExitLine.line s v q) = 1 ∧ B (ExitLine.line s v q) = s ∧
      ExitColumn.height v q (ExitLine.line s v q) = 0 := by
  simp only [ExitLine.line, map_add, map_smul, u.along, u.offset, u.clock, u.base,
    (height_zero v q).1, (height_zero v q).2, smul_eq_mul, mul_one, zero_add,
    add_zero, mul_zero, and_self]

end
end Three.ExitSensor
