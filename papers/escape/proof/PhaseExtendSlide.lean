import PhaseLinkFinal

/-! Recover the two rotating-axis velocity components by a scalar multiple of a fixed vector. -/
namespace Three.PhaseExtend
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}

lemma scalar (t : Edge) (j : Bool) (a : ℝ) (X : V ℝ) :
    Stretch.slide t j (a • X)=a • Stretch.slide t j X := by
  apply sub_eq_zero.mp
  apply Axial.determines t
  intro i
  rw [Axial.sub,Axial.scale]
  by_cases h:i=j
  · rw [h,selfSlide,selfSlide,sub_self]
  rw [otherSlide h,otherSlide h,smul_zero,sub_self]

lemma drift (u : Y ⋆₃ Y=1) (Z : V ℝ) (a : ℝ) :
    SpinRates.drift (a • Y) Z=((a^2)⁻¹*a) • (Z ×₃ Y) := by
  rw [SpinRates.drift,unit_sq u,cross_scaled,mul_smul]

lemma vector (m : Data) (t : Edge) (j : Bool) (ℓ : V ℝ) (u : Y ⋆₃ Y=1)
    (a b x : ℝ) :
    (rate m t j ℓ (x • Y) a b).pair=
    a • Stretch.slide t j ℓ+
    ((b*x) • Stretch.slide t (!j) Y+
       ((x^2)⁻¹*x) • Stretch.slide t (!j) (turn m t j ℓ ×₃ Y)) := by
  rw [PhaseRates.rate,body_pair,drift u,scalar,scalar,mul_smul b x]

end
end Three.PhaseExtend
