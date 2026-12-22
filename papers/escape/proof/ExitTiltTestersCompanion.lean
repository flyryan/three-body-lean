import ExitTiltTestersSpan

/-! Arranging the longitudinal components of a planar companion. -/
namespace Three.ExitTiltTesters
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests 
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


def lateral (v : Point) (D : Edge → ℝ) (i : Edge) := D i • J v i

def pair (v : Point) (T D : Edge → ℝ) (i : Edge) :=
  T i • cyc v i+D i • J v i

def along2 (r s : ℝ) : Edge → ℝ
  | .x => r
  | .y => s
  | .z => 0

theorem companion (p : Scalene v) (D : Edge → ℝ) :
    ∃ T : Edge → ℝ,tri (pair v T D)=0 := by
  have w : axis v ⋆₃ (-(tri (lateral v D)))=0 := by
    have h (i : Edge) : axis v ⋆₃ J v i=0 := by rw [dot_comm,ExitSpinPlane.J,cross_dot_l]
    rw [←neg_one_smul ℝ,dot_mul]
    simp only [tri,lateral,dot_add,dot_mul,h,mul_zero,add_zero]
  obtain ⟨r,s,t⟩:=plane p w
  refine ⟨along2 r s,?_⟩
  rw [eq_neg_iff_add_eq_zero] at t
  simp only [tri,pair,lateral,along2,zero_smul,zero_add] at t ⊢
  exact (show _=r • cyc v .x+s • cyc v .y+
    (D .x • J v .x+D .y • J v .y+D .z • J v .z) by abel).trans t

end
end Three.ExitTiltTesters
