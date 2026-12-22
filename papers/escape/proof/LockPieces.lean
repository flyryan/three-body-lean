import LockPlace

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! Exact impulse components. Keep the third denominator in radial
form, including at zero displacement. -/

lemma conjugate {T K r : ℝ} (w : K≠0) (n : r+T≠0) (b : r^2=T^2+K^2) :
    K/(r+T)=(r-T)/K := by
  field_simp
  linear_combination -b

namespace Axes

variable (R : Axes v)

lemma tiedPiece {i : Edge} {k T K e : ℝ} (n : k≠0) (w : K≠0) (d : e^2=1)
    (a : edgeAt v i=R.xy 1 (e*R.h))
    (f : edgeAt q i=k • R.xy (T-R.h*K) (e*(R.h*T+K))) :
    piece v q i=k⁻¹ • R.xy (ico R.h T K (rho k T K)) (e*isi R.h T K (rho k T K)) := by
  have z:=R.pos
  have h : edgeAt v i ⋆₃ edgeAt v i=R.L*R.dens := by
    rw [a,R.inner,dens]
    linear_combination R.L*R.h^2*d
  have g : center v q i=k*T := by
    rw [center,cov,speed,norm2,h,a,f,dot_mul,R.inner]
    apply (div_eq_iff (mul_ne_zero z.ne' R.posD.ne')).mpr
    unfold dens
    linear_combination k*R.L*R.h*(R.h*T+K)*d
  have j : size v q i=k*rho k T K := by
    refine basic_size n (OpenImpulse.speed_ne R.window.apart i) ?_
    rw [speed,speed,norm2,norm2,h,dens,f,mul_dot,dot_mul,R.inner]
    linear_combination k^2*R.L*(R.h*T+K)^2*d
  have m : impact v i q = (k*K) • R.xy (-R.h) e := by
    rw [impact_apply,g,f,a]
    ext l
    simp only [xy,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have b:=rho_ne (z:=T) n w
  have c:=side_plus (T:=T) n w
  have E : (k*rho k T K*(k*rho k T K+k*T))⁻¹*(k*K)=
      k⁻¹*(rho k T K)⁻¹*((rho k T K-T)/K) := by
    rw [←conjugate w c (rho_sq _ _ n),←mul_add]
    field_simp
  rw [piece,OpenImpulse.factor,m,g,j,a,smul_smul _ (k*K),E]
  ext l
  simp only [ico,isi,xy,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_inv]
  field_simp
  ring

lemma straightPiece {k T K : ℝ} (n : k≠0)
    (f : edgeAt q .z=k • R.xy (2*T) (2*K)) :
    piece v q .z=k⁻¹ • R.xy (sideX k T K) (sideY k T K) := by
  have z:=R.pos
  have g : center v q .z=k*T := by
    rw [center,cov,R.speedZ,R.third,f,dot_mul,R.inner]
    field_simp
    ring
  have j : size v q .z=k*rho k T K := by
    refine basic_size n (OpenImpulse.speed_ne R.window.apart .z) ?_
    rw [R.speedZ,speed,norm2,f,mul_dot,dot_mul,R.inner]
    ring
  have m : impact v .z q=k • R.xy 0 (2*K) := by
    rw [impact_apply,g,f,R.third]
    ext l
    simp only [xy,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [piece,OpenImpulse.factor,m,g,j,R.third,←mul_add]
  ext l
  simp only [sideX,sideY,xy,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_inv]
  generalize (rho k T K)⁻¹=A, (rho k T K+T)⁻¹=H
  field_simp
  ring

end Axes

end
end Three.Locked
