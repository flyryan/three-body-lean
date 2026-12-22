import ExitDirectionForward

/-! Positive position dilation scales the primitive with exponent minus one. -/
namespace Three.ExitDirection
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


lemma scale_center (v q : Point) (s : ℝ) (i : Edge) :
    center v (s • q) i=s*center v q i := (moment v i).map_smul s q

lemma scale_lift (v q : Point) (s : ℝ) (i : Edge) :
    liftSq v (s • q) i=s^2*liftSq v q i := by
  simp only [liftSq,scale_center,speed,norm2,PathForce.edge_smul,mul_dot,dot_mul]
  ring

lemma scale_beta (v q : Point) (n : s≠0) (i : Edge) :
    beta v (s • q) i=s⁻¹ • beta v q i := by
  rw [beta,beta,map_smul,scale_lift,mul_inv,smul_smul,smul_smul]
  congr 1
  field_simp

lemma scale_size (v q : Point) (n : 0<s) (i : Edge) :
    size v (s • q) i=s*size v q i := by
  rw [size,size,PathForce.dist_smul,abs_of_pos n,mul_div_assoc]

lemma scale_piece (v q : Point) (n : 0<s) (i : Edge) :
    piece v (s • q) i=s⁻¹ • piece v q i := by
  have h : tilt v (s • q) i=tilt v q i := by
    rw [tilt,tilt,scale_center,scale_size _ _ n,mul_div_mul_left _ _ n.ne']
  rw [piece,piece,h,scale_beta _ _ n.ne',scale_size _ _ n,mul_inv,smul_add,mul_smul,
    smul_comm (tilt v q i)]

theorem scale (m : Data) (v q : Point) (g : ℝ) (n : 0<s) :
    U m v g (s • q)=s⁻¹ • U m v g q := by
  simp only [ExitImpulse.U,tri,scale_piece _ _ n,map_smul,smul_add]

end
end Three.ExitDirection
