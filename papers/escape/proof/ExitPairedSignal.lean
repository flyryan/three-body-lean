import ExitVerticalFinal

/-! Bring two velocity coefficients to a common degree by one position factor. -/
namespace Three.ExitPaired
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitSensor ExitBoundary 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {ι : Type} {A B L : Observe} {M N : ι → Observe} {d : ℝ}


def normal (v : Point) (L : Observe) : Observe :=
  L.comp (ExitTransverse.cut v).toLinearMap

def signal (m : Data) (g : ℝ) (v q : Point) (A M N : Observe) (Q P : Point) :=
  ExitSensor.shot m g v q M Q P + A Q * ExitSensor.shot m g v q (normal v N) Q P

def scaled (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track)
    (A M N : Observe) (s t : ℝ) :=
  let R := X m g v b q h t s
  let k := product v R / product v q
  (A R)⁻¹ ^ 4 * (k*M (divided m g v b q h t s)) +
    A R * ((A R)⁻¹ ^ 4 * (k*normal v N (ExitThird.quotient m g v b q h t s)))

lemma remove (w : ExitTransverse.cut v (ExitResponse.C m g v b q h s)=0) (N : Observe)
    (t : ℝ) :
    normal v N (ExitThird.quotient m g v b q h t s)=
      t⁻¹*normal v N (divided m g v b q h t s) := by
  have e : normal v N (ExitResponse.C m g v b q h s)=0 := by
    change N (ExitTransverse.cut v (ExitResponse.C m g v b q h s))=0
    rw [w,map_zero]
  rw [ExitThird.quotient,map_smul,map_sub,e,sub_zero,smul_eq_mul]

lemma normalized (w : ExitTransverse.cut v (ExitResponse.C m g v b q h s)=0)
    (A M N : Observe) (u : 0<t) :
    (A (t⁻¹ • X m g v b q h t s))⁻¹ ^ 4 *
      signal m g v q A M N (t⁻¹ • X m g v b q h t s) (Y m g v b q h t s) =
    scaled m g v b q h A M N s t := by
  rw [signal,ExitSensor.degree _ _ _ _ _ _ _ _ u,ExitSensor.degree _ _ _ _ _ _ _ _ u,
    map_smul,smul_eq_mul,mul_add,ExitSensor.normalize _ _ _ u.ne' 4,
    mul_left_comm _ (t⁻¹ * A _) _,ExitSensor.normalize _ _ _ u.ne' 4]
  unfold scaled
  rw [remove w N t]
  ring

end
end Three.ExitPaired
