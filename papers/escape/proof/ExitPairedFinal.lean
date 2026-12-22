import ExitPairedSignal

/-! Normalize all readings on a late line where the second velocity response is planar. -/
namespace Three.ExitPaired
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitSensor ExitBoundary 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {ι : Type} {A B L : Observe} {M N : ι → Observe} {d : ℝ}


abbrev Labels (ι : Type) := Option (Option (Option ι))

def wt : Option (Option ι) → ℕ
  | none => 1
  | some none => 0
  | some (some _) => 4

def frame (m : Data) (g : ℝ) (v q : Point) (A B : Observe) (M N : ι → Observe)
    (Q P : Point) : Labels ι → ℝ :=
  Three.Radial.cons (A Q) (Three.Radial.cons (B Q)
    (Three.Radial.cons (ExitColumn.height v q Q)
      (fun i=>signal m g v q A (M i) (N i) Q P)))

def sample (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track)
    (A B : Observe) (M N : ι → Observe) (s t : ℝ) :=
  frame m g v q A B M N (t⁻¹ • X m g v b q h t s) (Y m g v b q h t s)

def lower (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track)
    (A B : Observe) (M N : ι → Observe) (s t : ℝ) :=
  let R := X m g v b q h t s
  Three.Radial.cons ((A R)⁻¹ * B R)
    (Three.Radial.cons (ExitColumn.height v q (Z m g v b q h t s))
      (fun i=>scaled m g v b q h A (M i) (N i) s t))

theorem transform (w : ExitTransverse.cut v (ExitResponse.C m g v b q h s)=0)
    (A B : Observe) (M N : ι → Observe) (u : 0<t) :
    ExitWeights.invert wt (sample m g v b q h A B M N s t) =
      Three.Radial.cons (ExitSensor.scale m g v b q h A s t) (lower m g v b q h A B M N s t) := by
  funext i
  rcases i with _|(_|(_|j))
  · change (A (t⁻¹ • X m g v b q h t s))⁻¹ = t / A (X m g v b q h t s)
    rw [map_smul,smul_eq_mul,mul_inv,inv_inv,div_eq_mul_inv]
  · exact congrFun (ExitSensor.transform m g v b q h A B A B s u) (some none)
  · exact congrFun (ExitSensor.transform m g v b q h A B A B s u) (some (some 0))
  · exact normalized w A (M j) (N j) u

end
end Three.ExitPaired
