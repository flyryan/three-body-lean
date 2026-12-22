import ExitPlaneFinal

/-! The two parameters of each normalized free-line quadratic. -/
namespace Three.ExitLine
noncomputable section
open RealPhase ImpulseGeometry ImpulseSieve ExitPlane
variable {q v w : Point} {m : Data} {δ h t : ℝ} {i j : Edge}


def center (v q : Point) (i : Edge) := cov v q i / speed v i

def liftSq (v q : Point) (i : Edge) := speed q i / speed v i - center v q i ^ 2

def line (s : ℝ) (v q : Point) := s • v + q

lemma expansion (v q : Point) (s : ℝ) (i : Edge) :
    speed (line s v q) i = s^2*speed v i+s*slope v q i+speed q i := by
  simp only [line,speed,ExitPlane.slope,norm2,cov,PathForce.edge_add,PathForce.edge_smul,
    dot_add,add_dot,mul_dot,dot_mul,dot_comm (edgeAt q i) (edgeAt v i)]
  ring

lemma ratio (p : Scalene v) (q : Point) (s : ℝ) (i : Edge) :
    speed (line s v q) i / speed v i = ExitPulse.normSq s (center v q i) (liftSq v q i) := by
  have w:=(p.positive i).ne'
  rw [expansion,ExitPulse.normSq,liftSq,center,ExitPlane.slope]
  field_simp
  ring

lemma positive (p : Scalene v) (m : Data) (d : δ ≠ 0) (i : Edge) :
    0<liftSq v (offset m v δ) i := by
  let q:=offset m v δ
  have a : 0 < (edgeAt v i ×₃ edgeAt q i) ⋆₃ (edgeAt v i ×₃ edgeAt q i) :=
    (RealPhase.sq_nonneg _).lt_of_ne (self_ne (p.skew m d i)).symm
  rw [cross_sq] at a
  change 0<speed v i * speed q i - cov v q i^2 at a
  have g:=p.positive i
  change 0<speed q i / speed v i - (cov v q i/speed v i)^2
  rw [div_pow]
  field_simp
  linarith

end
end Three.ExitLine
