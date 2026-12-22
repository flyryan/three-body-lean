import OpenTailFinal

/-! The squared transverse height on either nonradial edge. -/
namespace Three.OpenHeights
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


lemma side (p : Apart v) (q : Point) (i : Edge) :
    edgeAt v i ⋆₃ impact v i q = 0 := by
  rw [impact_apply,dot_sub,dot_mul]
  change cov v q i - center v q i * speed v i = 0
  rw [center,div_mul_cancel₀ _ (speed_ne p i),sub_self]

lemma self (p : Apart v) (q : Point) (i : Edge) :
    radial v q i q=liftSq v q i := by
  have a:=speed_ne p i
  rw [radial_apply,impact_apply,sub_dot,mul_dot,liftSq,center]
  change (speed q i - cov v q i/speed v i * cov v q i)/speed v i =
    speed q i/speed v i - (cov v q i/speed v i)^2
  field_simp

lemma squared (p : Apart v) (q : Point) (i : Edge) :
    (impact v i q ⋆₃ impact v i q) = speed v i * liftSq v q i := by
  have a := side p q i
  rw [←self p,radial_apply,mul_div_cancel₀ _ (speed_ne p i)]
  conv_lhs => rhs; rw [impact_apply]
  rw [dot_sub,dot_mul,dot_comm _ (edgeAt v i),a,mul_zero,sub_zero]

lemma height (p : Apart v) (e : impact v i q ≠ 0) : 0 < liftSq v q i := by
  have a : 0 < impact v i q ⋆₃ impact v i q :=
    lt_of_le_of_ne (RealPhase.sq_nonneg _) (self_ne e).symm
  rw [squared p] at a
  exact pos_of_mul_pos_right a (RealPhase.sq_nonneg _)

lemma flat (p : Apart v) (e : impact v i q = 0) : liftSq v q i = 0 := by
  rw [←self p,radial_apply,e,zero_dot,zero_div]

end
end Three.OpenHeights
