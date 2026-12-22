import ExitSpinPlaneAxes

/-! The signed impact height obtained from the actual acceleration. -/
namespace Three.ExitSpinPlane
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}


def alt (m : Data) (v : Point) (i : Edge) :=
  torque m v i*len (pole v)/speed v i

lemma live (p : Scalene v) (m : Data) (i : Edge) : alt m v i≠0 :=
  div_ne_zero (mul_ne_zero (p.turn m i) ((length_pos_iff _).mpr p.open_area)) (p.positive i).ne'

lemma incident (p : Scalene v) (m : Data) (i : Edge) :
    direct i (impact v i (offset m v 1))=alt m v i • J v i := by
  have q:=(p.positive i).ne'
  have n:=(length_pos_iff _).mpr p.open_area
  have a:=congrArg (fun x : V ℝ=>x ×₃ edgeAt v i) (ExitOff.reference m v 1 i)
  change (edgeAt v i ×₃ _) ×₃ edgeAt v i = _ at a
  rw [cross_double,perp p,zero_smul,sub_zero] at a
  change speed v i • impact v i (offset m v 1)=
    ((1*torque m v i) • pole v) ×₃ edgeAt v i at a
  rw [scaled_cross,one_mul] at a
  rw [direct_apply,←inv_smul_smul₀ q (impact v i (offset m v 1)),a,J,cyc,direct_apply,
    axis,SpanSpace.direction,scaled_cross,cross_scaled]
  simp only [smul_smul,alt]
  congr 1
  field_simp

lemma decomposition (p : Scalene v) (m : Data) (i : Edge) :
    cyc (offset m v 1) i=center v (offset m v 1) i • cyc v i + alt m v i • J v i := by
  rw [←incident p,impact_apply,map_sub,map_smul,cyc,cyc]
  abel

lemma sq (p : Scalene v) (m : Data) (i : Edge) :
    liftSq v (offset m v 1) i=alt m v i^2 := by
  apply mul_left_cancel₀ (p.positive i).ne'
  rw [←ExitKernel.length p,←same_dot i,incident p,mul_dot,dot_mul,height p]
  ring

end
end Three.ExitSpinPlane
