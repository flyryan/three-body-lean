import SampleWindowFinal

/-! An outgoing chart admits the radial edge. -/
namespace Three.OpenImpulse
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {X : ℝ → Point}


/-- On this half-line each edge has positive longitudinal coordinate. -/
def Ahead (v q : Point) := ∀ i, 0 < center v q i

lemma Ahead.apart (e : Ahead v q) : Apart q := by
  intro j h
  have a : edgeAt q j = 0 := by
    have b : edgeAt q j ⋆₃ edgeAt q j = 0 := by
      have z := speed_sq q j
      rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at z
      exact z
    exact by_contra fun e => self_ne e b
  have l := e j
  rw [center,cov,a,dot_zero,zero_div] at l
  exact lt_irrefl _ l

lemma speed_ne (p : Apart v) (i : Edge) : speed v i ≠ 0 := by
  rw [speed_sq]
  exact pow_ne_zero _ (p i)

lemma Ahead.pos (e : Ahead v q) (p : Apart v) (i : Edge) : 0 < size v q i :=
  div_pos (lt_of_le_of_ne (Real.sqrt_nonneg _) (e.apart i).symm)
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (p i).symm)

lemma Ahead.ne (e : Ahead v q) (p : Apart v) (i : Edge) :
    size v q i * (size v q i + center v q i) ≠ 0 :=
  (mul_pos (e.pos p i) (add_pos (e.pos p i) (e i))).ne'

def factor (v q : Point) (i : Edge) := (size v q i * (size v q i + center v q i))⁻¹

def piece (v q : Point) (i : Edge) :=
  (size v q i)⁻¹ • edgeAt v i + factor v q i • impact v i q

def U (m : Data) (v : Point) (g : ℝ) (q : Point) : Point :=
  tri fun i => act m v g i (piece v q i)

end
end Three.OpenImpulse
