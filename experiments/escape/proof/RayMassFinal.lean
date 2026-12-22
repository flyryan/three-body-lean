import RayMassTable

/-! Any three clocks on the outgoing ray lead to the two mixed sums plus pure powers. -/
namespace Three.RayMass
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayKernel RayKernels StraightRows
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} 

def selfN (m : Data) (x y : ℝ) (p : Edge → ℝ) (i : Edge) :=
  dn (gaps x y i) (table m x y i i) (p i)

def selfL (m : Data) (x y : ℝ) (i : Edge) :=
  dl (gaps x y i) (table m x y i i)

lemma all_normal {a b c : ℝ} (m : Data) (hx : 0<x) (hy : 0<y)
    (u : 0<s+a) (r : 0<s+b) (t : 0<s+c) (p : Edge → ℝ) (z : p .z = p .x + p .y) :
    RayChange.across m (gaps x y) (times a b c s) p x y =
      PoleTriangle.normal a b c x y (A m x y) (B m x y) (p .x) (p .y) s +
      PoleEquations.selfPart a b c (selfN m x y p .x) (selfN m x y p .y) (selfN m x y p .z) 4 s := by
  have hz:=add_pos hx hy
  obtain ⟨k,l,o,j,i,w⟩:=entries_xy m x y
  rw [expandN]
  simp only [bundle,totalN,gaps,times,cols,selfN]
  rw [bothN hx hy u r,bothN hy hz r t,bothN hz hx t u,diagN hx u,diagN hy r,diagN hz t]
  rw [k,l,o,j,i,w,z]
  rfl

lemma all_line {a b c : ℝ} (m : Data) (hx : 0<x) (hy : 0<y)
    (u : 0<s+a) (r : 0<s+b) (t : 0<s+c) :
    RayChange.parallel m (gaps x y) (times a b c s) x y =
      PoleTriangle.along a b c x y (A m x y) (B m x y) s +
      PoleEquations.selfPart a b c (selfL m x y .x) (selfL m x y .y) (selfL m x y .z) 3 s := by
  have hz:=add_pos hx hy
  obtain ⟨k,l,o,j,i,w⟩:=entries_xy m x y
  rw [expandL]
  simp only [bundle,totalL,gaps,times,cols,selfL]
  rw [bothL hx hy u r,bothL hy hz r t,bothL hz hx t u,diagL hx u,diagL hy r,diagL hz t]
  rw [k,l,o,j,i,w]
  rfl

end
end Three.RayMass
