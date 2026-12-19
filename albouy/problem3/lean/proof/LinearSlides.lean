import AngularPrime

/-! Check a polynomial translation formula on the coefficient field
and transport it to every commutative target. -/
namespace Three
noncomputable section
open MvPolynomial
variable {E A B : Type} [Field E] [CommRing A] [CommRing B]

lemma slide_comp (f : Poly E →+* A) (e : Vel E) (t : A) (g : A →+* B) :
    g.comp (slide f e t)=slide (g.comp f) e (g t) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,slide_C,slide_C,RingHom.comp_apply]
  · intro i
    rw [RingHom.comp_apply,slide_X,slide_X,map_add,map_mul,RingHom.comp_apply,RingHom.comp_apply]

lemma slide_at (x e : Vel E) (t : E) (p : Poly E) :
    slide (eval x) e t p=eval (x+t • e) p := by
  have k : slide (eval x) e t=eval (x+t • e) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [slide_C,eval_C,eval_C]
    · intro i
      rw [slide_X,eval_C,eval_X,eval_X];rfl
  exact DFunLike.congr_fun k p

lemma slide_universal [Infinite E] {e : Vel E} {p a : Poly E}
    (h : ∀ x t, eval (x+t • e) p=eval x p+eval x a*t)
    (f : Poly E →+* A) (u : A) : slide f e u p=f p+f a*u := by
  let g : Poly E →+* Polynomial (Poly E) := Polynomial.C
  have test (s : E) : slide (RingHom.id (Poly E)) e (C s) p=p+a*C s := by
    apply MvPolynomial.funext
    intro x
    rw [←RingHom.comp_apply,slide_comp]
    change slide (eval x) e (eval x (C s)) p=_
    rw [eval_C,slide_at,h,map_add,map_mul,eval_C]
  have ident : slide g e Polynomial.X p=Polynomial.C p+Polynomial.C a*Polynomial.X := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (show Function.Injective (C : E →+* Poly E)
      from fun _ _ k => by simpa using congrArg (eval (0:Vel E)) k)).mono
    rintro _ ⟨s,rfl⟩
    let v := Polynomial.evalRingHom (C s : Poly E)
    have e₀ : v.comp g=RingHom.id (Poly E) := by
      apply RingHom.ext
      intro x
      exact Polynomial.eval_C
    have e₁ : v Polynomial.X=C s := Polynomial.eval_X
    change v (slide g e Polynomial.X p)=v (g p+g a*Polynomial.X)
    rw [←RingHom.comp_apply,slide_comp,e₀,e₁,test,map_add,map_mul,
      ←RingHom.comp_apply v g,←RingHom.comp_apply v g,e₀,e₁];rfl
  let v := Polynomial.eval₂RingHom f u
  have e₀ : v.comp g=f := by
    apply RingHom.ext
    intro x
    exact Polynomial.eval₂_C _ _
  have e₁ : v Polynomial.X=u := Polynomial.eval₂_X _ _
  have w := congrArg v ident
  change v (slide g e Polynomial.X p)=v (g p+g a*Polynomial.X) at w
  rwa [←RingHom.comp_apply,slide_comp,e₀,e₁,map_add,map_mul,
    ←RingHom.comp_apply v g,←RingHom.comp_apply v g,e₀,e₁] at w

lemma slide_fixed [Infinite E] {e : Vel E} {p : Poly E}
    (h : ∀ x : Vel E, ∀ t : E, eval (x+t • e) p=eval x p)
    (f : Poly E →+* A) (u : A) : slide f e u p=f p := by
  simpa using slide_universal (a:=0) (p:=p) (e:=e) (by
    intro x t
    rw [h,map_zero,zero_mul,add_zero]) f u

def asForm (f : Vel E →ₗ[E] E) : Poly E := ∑ i, C (f (dvect E i))*X i

lemma asForm_weight (f : Vel E →ₗ[E] E) : Hom 1 (asForm f) :=
  IsHomogeneous.sum _ _ _ (fun i _ =>
    (show Hom 1 (X i:Poly E) from isHomogeneous_X _ _).C_mul _)

lemma asForm_eval (f : Vel E →ₗ[E] E) (x : Vel E) : eval x (asForm f)=f x := by
  have e : x=∑ i, x i • dvect E i := by
    funext j
    cases j <;> simp [Finset.sum_apply,dvect]
  rw [asForm,map_sum]
  conv_rhs => rw [e,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,eval_C,eval_X,map_smul,smul_eq_mul,mul_comm]

lemma flat_hom {p a : Poly E} {n} (k : Hom 1 a) (h : Hom n p) (r : Vel E) :
    Hom n (flatten a r p) := by
  have eq : flatten a r=eval₂Hom C (fun i => flatten a r (X i)) := by
    apply MvPolynomial.ringHom_ext
    · intro x;rw [flat_C,eval₂Hom_C]
    · intro i;rw [eval₂Hom_X']
  rw [eq]
  simpa only [one_mul] using! h.eval₂ (C : E →+* Poly E) _
    (fun _ => isHomogeneous_C _ _) (flat_weight k r)
end
end Three
