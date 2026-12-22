import ExitContactsFinal

/-! Signed components of the reflected difference on the cyclic edges. -/
namespace Three.ExitTiltAxis
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D : Edge → ℝ}


def axial (v b : Point) (i : Edge) :=
  orient i*(2*(pole v ⋆₃ edgeAt b i)/(pole v ⋆₃ pole v))*len (pole v)

def lift (v : Point) (A : Edge → ℝ) (i : Edge) := A i • axis v

lemma components (p : Scalene v) (b : Point) (i : Edge) :
    cyc (ExitTransverse.cut v b) i=lift v (axial v b) i := by
  have k:=(length_pos_iff _).mpr p.open_area
  rw [cyc,←ExitNormalField.edge,direct_apply]
  change orient i • (edgeAt b i-SpanSpace.mirror _ _) = _
  rw [SpanSpace.mirror,sub_sub_cancel,smul_smul,lift,axial,ExitSpinPlane.axis,SpanSpace.direction,
    smul_smul,mul_assoc _ (len (pole v)),mul_inv_cancel₀ k,mul_one]

lemma tri_lift (v : Point) (A : Edge → ℝ) :
    tri (lift v A)=tri A • axis v := by
  simp only [tri,lift,add_smul]

end
end Three.ExitTiltAxis
