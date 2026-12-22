import LockProjection
import LockLengths

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! Parameterize the perturbed position by two transverse coordinates
with common signed length unit k. -/

namespace Axes
variable (R : Axes v)

def place (k z α β : ℝ) := R.base (k*z) k + k • R.cut α β

lemma placeX (k z α β : ℝ) :
    edgeAt (R.place k z α β) .x =
      k • R.xy (z+α-R.h*(1+β)) (R.h*(z+α)+(1+β)) := by
  rw [place,PathForce.edge_add,PathForce.edge_smul,R.baseX,R.cutX]
  ext i
  simp only [xy,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

lemma placeY (k z α β : ℝ) :
    edgeAt (R.place k z α β) .y =
      k • R.xy (z+ -α-R.h*(1+ -β)) (-(R.h*(z+ -α)+(1+ -β))) := by
  rw [place,PathForce.edge_add,PathForce.edge_smul,R.baseY,R.cutY]
  ext i
  simp only [xy,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

lemma placeZ (k z α β : ℝ) :
    edgeAt (R.place k z α β) .z=k • R.xy (2*(z-R.h)) (2*(R.h*α+β)) := by
  rw [place,PathForce.edge_add,PathForce.edge_smul,R.baseZ,R.cutZ]
  ext i
  simp only [xy,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

lemma motion (k z p q u w t s : ℝ) :
    R.place k z (t*p+s*u) (t*q+s*w) =
    R.base (k*z) k+t • (k • R.cut p q)+s • (k • R.cut u w) := by
  unfold place
  apply edge_ext <;>
    simp only [PathForce.edge_add,PathForce.edge_smul,R.cutX,R.cutY] <;>
    ext i <;>
    simp only [xy,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;>
    ring

end Axes

lemma basic_size {q : Point} {i : Edge} {k T K : ℝ}
    (n : k≠0) (b : speed v i≠0)
    (a : speed q i= k^2*(T^2+K^2)*speed v i) :
    size v q i=k*rho k T K := by
  suffices size v q i=Real.sqrt (k^2*(T^2+K^2)) by
    rw [rho,mul_inv_cancel_left₀ n,this]
  have c : size v q i ^ 2=k^2*(T^2+K^2) := by
    rw [size_sq,liftSq,a,mul_div_cancel_right₀ _ b]
    ring
  have e : 0≤size v q i := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [←c,Real.sqrt_sq e]

lemma side_plus {k T K : ℝ} (n : k≠0) (b : K≠0) : rho k T K+T≠0 := by
  intro e
  have d:=rho_sq T K n
  rw [eq_neg_of_add_eq_zero_left e,neg_sq] at d
  exact pow_ne_zero 2 b (by linear_combination -d)

end
end Three.Locked
