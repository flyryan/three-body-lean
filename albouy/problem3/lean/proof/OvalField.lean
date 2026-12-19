import OvalPositive

/-! The kinetic form in the real prime field representation. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {Z : E → E} {t : Edge}


lemma atWeight (w : Ruler.At m h ℓ S φ) :
    weight m (φ.comp sc) (φ ∘ velocity) (φ ∘ velocity)=φ (sc (2*m.mass)*m.T) := by
  rw [←mapWeight,←sub_eq_zero,←map_sub,w.vanishes]
  rintro _ ⟨x,j,rfl⟩
  have k := w.valid x j
  have e : (observe (relative x)).comp sc=RingHom.id ℝ := RingHom.ext (read_scalar k)
  rw [map_sub,mapWeight,e,read_v k,map_mul,read_T k,read_scalar k,
    ordinary m k.2.2,sub_self]

lemma heldWeight (w : Ruler.At m h ℓ S φ) (d : Law Z) (l : Fibre.Fixes φ Z) :
    Z (weight m (φ.comp sc) (φ ∘ velocity) (φ ∘ velocity))=0 := by
  have v := w.variation d l
  have y : Z (φ m.T)=0 := by
    have g : Z (φ m.H)=0 := v.energy
    rw [Data.H,map_sub,d.sub,show Z (φ m.U)=0 from l _,sub_zero] at g
    exact g
  rw [atWeight w,map_mul,prodD d,y,show Z (φ (sc (2*m.mass)))=0 from v.base _,
    zero_mul,mul_zero,zero_add]

open MvPolynomial

lemma cartRead (φ : Phase →+* E) (f : CartesianRing) :
    φ (cartIn f)=eval₂ (φ.comp sc) (Sum.elim (φ ∘ velocity) (φ ∘ position)) f := by
  suffices φ.comp cartIn=eval₂Hom (φ.comp sc) (Sum.elim (φ ∘ velocity) (φ ∘ position)) from
    DFunLike.congr_fun this f
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,cart_c,eval₂Hom_C,RingHom.comp_apply]
  rintro (i|i)
  · rw [RingHom.comp_apply,cart_v,eval₂Hom_X'];rfl
  rw [RingHom.comp_apply,cart_q,eval₂Hom_X'];rfl

end
end Three.Oval
