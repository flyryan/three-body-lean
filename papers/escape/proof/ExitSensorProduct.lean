import ExitSensorDual

/-! A common polynomial factor for all impact denominators. -/
namespace Three.ExitSensor
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}


def product (v Q : Point) := liftSq v Q .x * liftSq v Q .y * liftSq v Q .z

def other (v Q : Point) : Edge → ℝ
  | .x => liftSq v Q .y * liftSq v Q .z
  | .y => liftSq v Q .x * liftSq v Q .z
  | .z => liftSq v Q .x * liftSq v Q .y

lemma remove (v Q : Point) (i : Edge) : product v Q = other v Q i * liftSq v Q i := by
  cases i <;> simp only [other, product] <;> ring

lemma product_line (p : Scalene v) (q : Point) (s : ℝ) :
    product v (ExitLine.line s v q) = product v q := by
  simp only [product, free_lift p]

lemma product_scale (v Q : Point) (t : ℝ) : product v (t • Q) = t^6 * product v Q := by
  simp only [product, scale_lift]
  ring

lemma product_pos (r : ExitImpulse.regular v q) : 0 < product v q :=
  mul_pos (mul_pos (r .x) (r .y)) (r .z)

def shot (m : Data) (g : ℝ) (v q : Point) (M : Observe) (Q P : Point) : ℝ :=
  product v Q / product v q * M (ExitDirection.remainder m v g 1 Q P)

theorem degree (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (M : Observe)
    (s : ℝ) (u : 0<t) :
    shot m g v q M (t⁻¹ • X m g v b q h t s) (Y m g v b q h t s) =
      t⁻¹ ^ 4 * (product v (X m g v b q h t s) / product v q *
        M (divided m g v b q h t s)) := by
  rw [shot, ExitFamily.read u, product_scale, map_smul, smul_eq_mul]
  have e : t⁻¹ ^ 6 * t ^ 2 = t⁻¹ ^ 4 := by field_simp
  rw [← e]
  ring

end
end Three.ExitSensor
