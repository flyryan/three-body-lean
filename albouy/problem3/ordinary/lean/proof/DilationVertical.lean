import DilationMotion

/-! The first two vertical derivatives are independent horizontal displacements of the positions. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {E : Type} [Field E] [LinearOrder E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y V₁ : Idx → E} {r f : Edge → E}
variable {H : E → E}
namespace Motion
variable (v : Motion m g Q U A F Z)
include v


lemma triangle : Ruler.x Q ×₃ Ruler.y Q≠0 := by
  obtain ⟨_,_,w,_⟩ := v.force
  exact w.triangle

lemma force_spin : Sphere.spin m g Q A=0 := by
  obtain ⟨_,f,_,rfl⟩ := v.force
  exact Rigidity.horizontal m g f Q

lemma velocity : Moves g Q U := ⟨F,v.flow,v.q⟩

lemma tangent : Moves g Q (Z ∘ U) := holds v.vertical v.fixed v.velocity
lemma second : Moves g Q (Z ∘ (Z ∘ U)) := holds v.vertical v.fixed v.tangent

lemma zero : Sphere.spin m g Q (Z ∘ U)=0 := by
  have a := v.angular Z v.vertical
  rw [spin_rate m v.vertical,v.fixed,zero_left,zero_add] at a
  exact a

lemma zero_second : Sphere.spin m g Q (Z ∘ (Z ∘ U))=0 :=
  spin_next v.vertical v.zero (by rw [v.fixed,zero_left])

lemma independent [IsStrictOrderedRing E] (c : E) : Z ∘ (Z ∘ U)≠c • (Z ∘ U) := by
  intro h
  have e := congrArg Z v.energy
  rw [metric_rate m v.vertical,h,Oval.sym m _ U,Oval.coeff,Oval.sym m _ (Z ∘ U) U,
    v.energy,mul_zero,add_zero,v.vertical.law.zero] at e
  exact (Oval.positive m g v.active).ne' e

lemma nonradial [IsStrictOrderedRing E] (a : E) : Z ∘ U≠a • Q := by
  intro l
  have t : a≠0 := fun h => v.active (by rw [l,h,zero_smul])
  have b := congrArg (fun x => Z ∘ x) l
  change Z ∘ (Z ∘ U)=Z ∘ (a • Q) at b
  rw [coeffV v.vertical.law,v.fixed,smul_zero,add_zero] at b
  apply v.independent (Z a/a)
  rw [b,l,smul_smul,div_mul_cancel₀ _ t]

end Motion

end
end Three.Dilation
