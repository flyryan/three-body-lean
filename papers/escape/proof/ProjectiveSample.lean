import ProjectiveCone

/-! The generic point tests every real dilation, including zero. -/
namespace Three.Projective
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial


lemma lift (φ : Phase →+* E) (t : ℝ) :
    (φ.comp embedQ).comp (expand t)=sample φ t := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,expand,eval₂Hom_C,sample,eval₂Hom_C]
    rfl
  intro i
  rw [RingHom.comp_apply,expand,eval₂Hom_X',sample,eval₂Hom_X',Pi.smul_apply,smul_eq_mul,
    map_mul]
  rfl

lemma samples (w : Ruler.At m h ℓ S φ) (p : R) :
    p∈cone S ↔ ∀ t, sample φ t p=0 := by
  have e (t : ℝ) : sample φ t p=0 ↔ expand t p∈positionEquations S := by
    rw [←lift,Tilt.proj_eq w.valid,←w.kernel]
    rfl
  simp only [e]
  constructor
  · intro k t r j
    rw [←RingHom.comp_apply,read]
    exact k r j t
  intro k r j t
  rw [←read,RingHom.comp_apply]
  exact k t r j

end
end Three.Projective
