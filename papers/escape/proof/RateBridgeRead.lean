import RateBridgeFixed

/-! Reading the two-stage Cartesian polynomial ring on real snapshots. -/
namespace Three.RateBridge
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre ZPlane
variable {E : Type} [Field E] [CharZero E] {φ : Phase →+* E} {Z F : E → E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {i j : Idx}


open MvPolynomial Freedom

def cart : Cartesian →+* Phase := eval₂Hom embedQ velocity

lemma input (i) : cart (X i)=velocity i := eval₂Hom_X' _ _ _

lemma coeff (a : R) : cart (C a)=embedQ a := eval₂Hom_C _ _ _

lemma read {r : Snapshot} (v : m.Valid r) :
    (observe (relative r)).comp cart=eval₂Hom (eval r.1.pair) r.2.pair := by
  apply MvPolynomial.ringHom_ext
  · intro c;rw [RingHom.comp_apply,coeff,applyQ v,eval₂Hom_C]
  intro i
  rw [RingHom.comp_apply,input,eval₂Hom_X']
  change sample r.1.pair r.2.pair _=_
  rw [sample_eq (r.1.admissible.mpr v.1),velocity,at_X]

omit [CharZero E] in
lemma vanishes (w : Ruler.At m h ℓ S φ) (f : Cartesian) :
    φ (cart f)=0 ↔ f∈equations S := by
  rw [w.vanishes,Freedom.mem]
  constructor
  · intro a r l
    rw [←read (w.valid r l),RingHom.comp_apply]
    exact a _ (Set.mem_image_of_mem relative l)
  rintro a _ ⟨r,l,rfl⟩
  rw [←RingHom.comp_apply,read (w.valid _ l)]
  exact a _ l

omit [CharZero E] in
lemma first (i) (z : Law Z) (g : Fibre.Fixes φ Z) (b : Z (φ (velocity i))=0) :
    ∀ f, Z (((φ.comp cart).comp (scalar i)) f)=0 := by
  intro f
  change Z ((φ.comp cart) (Polynomial.eval₂ C (X i) f))=0
  rw [Polynomial.hom_eval₂,show (φ.comp cart) (X i)=φ (velocity i) from congrArg φ (input i)]
  apply added z _ b
  intro a
  simp only [RingHom.comp_apply,coeff]
  exact g (pos a)

end
end Three.RateBridge
