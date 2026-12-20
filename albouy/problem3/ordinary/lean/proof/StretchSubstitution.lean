import StretchApply

/-! The scaling operation is polynomial in the original positions. This transfers identities to every real state, including those where an axis vanishes. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {E : Type} [Field E] {c : ℝ →+* E} {D F : E → E} {q u v : Idx → E}
  {t : Edge}


open MvPolynomial

def joined (t : Edge) (x y : V R) : Idx → R :=
  match t with
  | .x => pack x (fun i => (y i-x i)*C (2:ℝ)⁻¹)
  | .y => pack (fun i => (y i-x i)*C (2:ℝ)⁻¹) x
  | .z => pack (fun i => (x i+y i)*C (2:ℝ)⁻¹) (fun i => (x i-y i)*C (2:ℝ)⁻¹)

def substitute (t : Edge) (a b : ℝ) : R →+* R :=
  eval₂Hom C (joined t ((C a : R) • B t (X : Idx → R)) ((C b : R) • Axial.H t (X : Idx → R)))

lemma read_joined (f : R →+* E) (t : Edge) (x y : V R) :
    f ∘ joined t x y=arrange t (f ∘ x) (f ∘ y) := by
  have h : f (C (2:ℝ)⁻¹)=2⁻¹ := by
    change (f.comp C) (2:ℝ)⁻¹=_
    rw [map_inv₀,map_ofNat]
  funext i
  cases t <;> cases i <;>
    simp [joined,arrange,pack,h,div_eq_mul_inv]

lemma read_substitute (f : R →+* E) (t : Edge) (a b : ℝ) (p : R) :
    f (substitute t a b p)=eval₂ (f.comp C) (resize t (f ∘ X) (f (C a)) (f (C b))) p := by
  suffices k : f.comp (substitute t a b)=eval₂Hom (f.comp C)
      (resize t (f ∘ X) (f (C a)) (f (C b))) from DFunLike.congr_fun k p
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,substitute,eval₂Hom_C,eval₂Hom_C,RingHom.comp_apply]
  intro i
  rw [RingHom.comp_apply,substitute,eval₂Hom_X',eval₂Hom_X']
  have j := read_joined f t ((C a : R) • B t (X : Idx → R)) ((C b : R) • Axial.H t (X : Idx → R))
  rw [smap,smap,show f ∘ B t X=B t (f ∘ X) from hom f t false _,
    show f ∘ Axial.H t X=Axial.H t (f ∘ X) from hom f t true _] at j
  exact congrFun j i

lemma read_poly (f : R →+* E) (p : R) : eval₂ (f.comp C) (f ∘ X) p=f p := by
  suffices k : eval₂Hom (f.comp C) (f ∘ X)=f from DFunLike.congr_fun k p
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [eval₂Hom_C,RingHom.comp_apply]
  intro i
  rw [eval₂Hom_X',Function.comp_apply]

end
end Three.Stretch
