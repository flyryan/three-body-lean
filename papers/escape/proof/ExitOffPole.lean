import ExitOffSigned

/-! A nonzero planar area survives the impact differential. -/
namespace Three.ExitOff
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


lemma reference (m : Data) (v : Point) (δ : ℝ) (i : Edge) :
    edgeAt v i ×₃ impact v i (offset m v δ)=(δ*torque m v i) • pole v := by
  rw [impact_apply,cross_diff,cross_scaled,cross_self,smul_zero,sub_zero,offset,
    PathForce.edge_smul,cross_scaled,relative_torque,mul_smul]

lemma measured (p : Scalene v) (m : Data) (d : δ≠0) (i : Edge) (Y : Point) :
    (edgeAt v i ×₃ bend v (offset m v δ) i Y) ⋆₃ pole v =
      -((edgeAt v i ×₃ edgeAt Y i) ⋆₃ pole v) / liftSq v (offset m v δ) i := by
  apply mul_left_cancel₀ (mul_ne_zero d (p.turn m i))
  have e:=reverse p (offset m v δ) i Y
  rw [reference,dot_mul,dot_mul] at e
  rw [e]
  ring

lemma area (p : Scalene v) (a : i≠j) :
    (edgeAt v i ×₃ edgeAt v j) ⋆₃ pole v ≠0 := by
  have r:=cross_flip (edgeAt v .y) (edgeAt v .x)
  have n:=self_ne p.open_area
  have rn : (-(edgeAt v .x ×₃ edgeAt v .y)) ⋆₃ pole v ≠0 := by
    rw [←neg_one_smul ℝ,mul_dot]
    exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) n
  cases i <;> cases j <;> first | contradiction | exact n |
    (simp only [at_z,cross_sum,sum_cross,cross_self,r,add_zero,zero_add]
     first | exact n | exact rn)

end
end Three.ExitOff
