import ExitKernelFinal

/-! The normal component of a cross product is detected by the impact vector. -/
namespace Three.ExitOff
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


lemma mixed {u X Z : V ℝ} (p : u ⋆₃ Z=0) :
    (u ×₃ X) ⋆₃ (u ×₃ Z) = (u ⋆₃ u) * (Z ⋆₃ X) := by
  rw [dot_cycle,cross_double,sub_dot,mul_dot,mul_dot,p,mul_zero,
    sub_zero,dot_comm X Z]

lemma same (p : Scalene v) (q : Point) (i : Edge) (Y : Point) :
    (impact v i q ⋆₃ bend v q i Y) =
       -(impact v i q ⋆₃ edgeAt Y i) / liftSq v q i := by
  rw [delta_apply,dot_mul,dot_sub,radial_impact p,dot_mul,beta,dot_mul,length p]
  by_cases e : liftSq v q i=0
  · simp [e]
  rw [radial_apply]
  have u:=(p.positive i).ne'
  field_simp
  ring

lemma reverse (p : Scalene v) (q : Point) (i : Edge) (Y : Point) :
    ((edgeAt v i ×₃ bend v q i Y) ⋆₃ (edgeAt v i ×₃ impact v i q)) =
    -((edgeAt v i ×₃ edgeAt Y i) ⋆₃ (edgeAt v i ×₃ impact v i q)) / liftSq v q i := by
  rw [mixed (perp p _ _),mixed (perp p _ _),same p]
  ring

end
end Three.ExitOff
