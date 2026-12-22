import ExitKernelLength

/-! The inverse squared impact and its proposed differential on a single edge. -/
namespace Three.ExitKernel
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


def beta (v q : Point) (i : Edge) := (liftSq v q i)⁻¹ • impact v i q

def mirror (v q : Point) (i : Edge) : VectorRead :=
  impact v i - ((2:ℝ) • radial v q i).smulRight (beta v q i)

def bend (v q : Point) (i : Edge) : VectorRead :=
  (liftSq v q i)⁻¹ • mirror v q i

lemma reflect_apply (v q : Point) (i : Edge) (Y : Point) :
    mirror v q i Y=impact v i Y - (2*radial v q i Y) • beta v q i := by
  simp only [mirror,LinearMap.sub_apply,LinearMap.smulRight_apply,LinearMap.add_apply,
    two_smul,two_mul]

lemma delta_apply (v q : Point) (i : Edge) (Y : Point) :
    bend v q i Y=(liftSq v q i)⁻¹ •
      (impact v i Y - (2*radial v q i Y) • beta v q i) := by
  rw [bend,LinearMap.smul_apply,reflect_apply]

lemma beta_perp (p : Scalene v) (q : Point) (i : Edge) :
    edgeAt v i ⋆₃ beta v q i = 0 := by
  rw [beta,dot_mul,perp p,mul_zero]

lemma delta_perp (p : Scalene v) (q : Point) (i : Edge) (Y : Point) :
    edgeAt v i ⋆₃ bend v q i Y=0 := by
  rw [delta_apply,dot_mul,dot_sub,perp p,dot_mul,beta_perp p,mul_zero,sub_zero,mul_zero]

lemma cancel (p : Scalene v) (a : liftSq v q i ≠0) :
    bend v q i q = -beta v q i := by
  have e : (2*liftSq v q i) • beta v q i = (2:ℝ) • impact v i q := by
    rw [beta,mul_smul,smul_inv_smul₀ a]
  have f : impact v i q - (2:ℝ) • impact v i q = -impact v i q := by rw [two_smul]; abel
  rw [delta_apply,collect p,e,f,smul_neg]
  rfl

lemma axial (p : Scalene v) (q : Point) (h : edgeAt Y i = s • edgeAt v i) :
    bend v q i Y = 0 := by
  have k : center v Y i=s := by
    rw [center,cov,h,dot_mul]
    exact mul_div_cancel_right₀ s (p.positive i).ne'
  have r : radial v q i Y=0 := by
    rw [radial_apply,h,dot_mul,dot_comm,perp p,mul_zero,zero_div]
  rw [delta_apply,impact_apply,k,h,sub_self,r,mul_zero,zero_smul,sub_zero,smul_zero]

end
end Three.ExitKernel
