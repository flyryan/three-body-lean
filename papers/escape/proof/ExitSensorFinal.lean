import ExitSensorProduct

/-! Five readings at a single state and their normalization. -/
namespace Three.ExitSensor
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}


abbrev Label := Option (Option (Fin 3))

def weights : Option (Fin 3) → ℕ
  | none => 1
  | some i => ![0,4,4] i

def five (m : Data) (g : ℝ) (v q : Point) (A B M N : Observe) (Q P : Point) : Label → ℝ :=
  Three.Radial.cons (A Q) (Three.Radial.cons (B Q)
    ![ExitColumn.height v q Q, shot m g v q M Q P, shot m g v q N Q P])

def sample (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track)
    (A B M N : Observe) (s t : ℝ) :=
  five m g v q A B M N (t⁻¹ • X m g v b q h t s) (Y m g v b q h t s)

lemma normalize (t a z : ℝ) (u : t ≠ 0) (n : ℕ) :
    (t⁻¹*a)⁻¹^n * (t⁻¹^n*z) = a⁻¹^n*z := by
  simp only [mul_inv, inv_inv, mul_pow]
  rw [show t^n * a⁻¹^n * (t⁻¹^n*z) = a⁻¹^n*(t^n*t⁻¹^n)*z by ring,
    ←mul_pow,mul_inv_cancel₀ u,one_pow,mul_one]

lemma third (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (s : ℝ)
    (u : 0<t) :
    ExitColumn.height v q (t⁻¹ • X m g v b q h t s) =
      ExitColumn.height v q (Z m g v b q h t s) := by
  have e : ExitColumn.height v q (ExitLine.line s v q) = 0 := by
    rw [ExitLine.line,map_add,map_smul,(height_zero v q).1,(height_zero v q).2,
      smul_zero,add_zero]
  rw [X_eq, map_smul, map_add, e, zero_add, map_smul, inv_smul_smul₀ u.ne']

def scale (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (A : Observe)
    (s t : ℝ) :=
  t / A (X m g v b q h t s)

def lower (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (A B M N : Observe)
    (s t : ℝ) : Option (Fin 3) → ℝ :=
  let R := X m g v b q h t s
  let w := (A R)⁻¹^4
  let k := product v R / product v q
  let z := divided m g v b q h t s
  Three.Radial.cons ((A R)⁻¹ * B R)
    ![ExitColumn.height v q (Z m g v b q h t s), w * (k*M z), w * (k*N z)]

set_option maxHeartbeats 540000 in
theorem transform (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track)
    (A B M N : Observe) (s : ℝ) (u : 0<t) :
    ExitWeights.invert weights (sample m g v b q h A B M N s t) =
      Three.Radial.cons (scale m g v b q h A s t) (lower m g v b q h A B M N s t) := by
  funext i
  rcases i with _|(_|j)
  · change (A (t⁻¹ • X m g v b q h t s))⁻¹ = t / A (X m g v b q h t s)
    rw [map_smul,smul_eq_mul,mul_inv,inv_inv,div_eq_mul_inv]
  · change (A (t⁻¹ • X m g v b q h t s))⁻¹ ^ 1 * B (t⁻¹ • X m g v b q h t s) =
      (A (X m g v b q h t s))⁻¹ * B (X m g v b q h t s)
    simp only [map_smul,smul_eq_mul]
    simpa only [pow_one] using normalize t (A (X m g v b q h t s))
      (B (X m g v b q h t s)) u.ne' 1
  fin_cases j
  · change _ ^ (0:ℕ) * ExitColumn.height v q (t⁻¹ • X m g v b q h t s) =
      ExitColumn.height v q (Z m g v b q h t s)
    rw [pow_zero,one_mul,third _ _ _ _ _ _ _ u]
  · change (A (t⁻¹ • X m g v b q h t s))⁻¹ ^ 4 * shot m g v q M
      (t⁻¹ • X m g v b q h t s) (Y m g v b q h t s) = _
    rw [degree _ _ _ _ _ _ _ _ u, map_smul, smul_eq_mul]
    exact normalize _ _ _ u.ne' 4
  · change (A (t⁻¹ • X m g v b q h t s))⁻¹ ^ 4 * shot m g v q N
      (t⁻¹ • X m g v b q h t s) (Y m g v b q h t s) = _
    rw [degree _ _ _ _ _ _ _ _ u, map_smul, smul_eq_mul]
    exact normalize _ _ _ u.ne' 4

end
end Three.ExitSensor
