import ConeVariations

/-! Eliminate the kinetic multiplier without integrating it.
If the first isolated pulse has unknown p, the next has unknown
(v·v) p + tilt. Its right side is at most quadratic on free lines. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type} [Field R] [Field K] [CharZero K] (M : System R K)
    {G b k : Poly K}

lemma adjusted_pulse (hg : G∈M.H.L) (nz : M.kin≠0) (u : M.PairLaws G b k) (e) :
    ∃ p∈scaled M.H.L, M.OnPulse e (M.pulseRhs e G) p := by
  obtain ⟨p,h⟩ := M.on_pulse hg nz u e
  apply OnPulse.rational (p:=(M.vel e ⋆₃ M.vel e)*p+M.tilt e G) (M.rhs_rigid hg e)
  unfold OnPulse at h ⊢
  rw [M.law.add,prodD M.law,dif_sq M.law,M.dv,dot_zero,pulseRhs,oblique]
  simp only [map_mul,map_sub,map_add,map_zero,map_ofNat,M.tilt_rate u.lead,map_neg] at h ⊢
  linear_combination cut M.kin (M.vel e ⋆₃ M.vel e)*h

lemma oblique_rate (h : M.D G=M.kin*b) (e) :
    cut M.kin (M.D (M.oblique e G))=
      cut M.kin (2*(M.q e ⋆₃ M.vel e)*M.shear e G) := by
  rw [oblique,M.law.sub,prodD M.law,prodD M.law,dif_sq M.law,dif_dot M.law,
    M.dq,M.dv,dot_zero,dot_zero]
  simp only [map_mul,map_sub,map_add,map_zero,map_ofNat,M.tilt_rate h,M.dW_cone h,map_neg]
  ring

lemma rhs_rate (h : M.D G=M.kin*b) (e) :
    cut M.kin (M.D (M.pulseRhs e G))=
      cut M.kin (-2*(M.q e ⋆₃ M.vel e)*M.shear e G) := by
  rw [pulseRhs,M.law.sub,prodD M.law,prodD M.law,dif_two M.law,dif_sq M.law,M.dq]
  simp only [map_mul,map_sub,map_add,map_zero,map_ofNat,M.oblique_rate h,M.shear_rate h,map_neg]
  ring

lemma under_kin {x y} (h : cut M.kin x=cut M.kin y) :
    cut M.kin (M.D x)=cut M.kin (M.D y) := by
  obtain ⟨Y,l⟩ := project_cut M.law (show M.kin∣M.D M.kin by rw [M.stream_kin];exact dvd_zero _)
  rw [←l.agree,h,l.agree]

lemma rhs_second (h : M.D G=M.kin*b) (e) :
    cut M.kin (M.D (M.D (M.pulseRhs e G)))=
      cut M.kin (-2*(M.vel e ⋆₃ M.vel e)*M.shear e G) := by
  rw [M.under_kin (M.rhs_rate h e),prodD M.law,prodD M.law,M.law.neg,dif_two M.law,
    dif_dot M.law,M.dq,M.dv,dot_zero]
  simp only [map_mul,map_add,map_zero,M.shear_rate h,map_neg]
  ring

lemma rhs_third (h : M.D G=M.kin*b) (e) :
    cut M.kin (M.D (M.D (M.D (M.pulseRhs e G))))=0 := by
  rw [M.under_kin (M.rhs_second h e),prodD M.law,prodD M.law,M.law.neg,dif_two M.law,
    dif_sq M.law,M.dv,dot_zero]
  simp only [map_mul,map_add,map_zero,M.shear_rate h,map_neg]
  ring

#print axioms adjusted_pulse
#print axioms rhs_third
end
end Three.System
