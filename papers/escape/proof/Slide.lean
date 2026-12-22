import ExtraVariable

/-! The polynomial change w ↦ w + t e embeds a polynomial ring
into the one-variable extension of an affine hypersurface. -/
namespace Three
noncomputable section
open MvPolynomial

variable {E : Type} [Field E] {A : Type} [CommRing A]
abbrev hypersurface (F : Poly E) := Poly E ⧸ Ideal.span {F}
abbrev cut (F : Poly E) : Poly E →+* hypersurface F := Ideal.Quotient.mk (Ideal.span {F})

lemma cut_zero {F p : Poly E} : cut F p=0 ↔ F∣p :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma cut_self (F : Poly E) : cut F F=0 := cut_zero.mpr (dvd_refl _)

def slide (φ : Poly E →+* A) (e : Vel E) (t : A) : Poly E →+* A :=
  eval₂Hom (φ.comp C) (fun i => φ (X i)+t*φ (C (e i)))

lemma slide_C (φ : Poly E →+* A) (e : Vel E) (t : A) (v : E) :
    slide φ e t (C v)=φ (C v) := eval₂Hom_C _ _ _

lemma slide_X (φ : Poly E →+* A) (e : Vel E) (t : A) (i) :
    slide φ e t (X i)=φ (X i)+t*φ (C (e i)) := eval₂Hom_X' _ _ _

def sweep (F : Poly E) (e : Vel E) : Poly E →+* Polynomial (hypersurface F) :=
  slide (E:=E) (A:=Polynomial (hypersurface F)) (Polynomial.C.comp (cut F)) e Polynomial.X

lemma sweep_C (F : Poly E) (e : Vel E) (v : E) :
    sweep F e (C v)=Polynomial.C (cut F (C v)) := by unfold sweep;rw [slide_C];rfl

lemma sweep_X (F : Poly E) (e : Vel E) (i) : sweep F e (X i)=
    Polynomial.C (cut F (X i))+Polynomial.X*Polynomial.C (cut F (C (e i))) :=
  by unfold sweep;rw [slide_X];rfl

structure Sliding (F a d : Poly E) (e : Vel E) : Prop where
  start : Prime F
  axis : Prime (cut F a)
  unit : IsUnit (cut F d)
  fixed (A : Type) [CommRing A] (φ : Poly E →+* A) (t : A) :
    slide φ e t (a*d)=φ (a*d)
  delta (A : Type) [CommRing A] (φ : Poly E →+* A) (t : A) :
    slide φ e t F=φ F+φ (a*d)*t

namespace Sliding
variable {F a d : Poly E} {e : Vel E} (v : Sliding F a d e)
include v

lemma nz : a*d≠0 := by
  have hp : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime v.start.ne_zero).mpr v.start
  exact fun z => mul_ne_zero v.axis.ne_zero v.unit.ne_zero (by rw [←map_mul,z,map_zero])

lemma cancel (j : Poly E →+* A) (t : A) (h : j F=j (a*d)*t) :
    ∃ g : Polynomial (hypersurface F) →+* A, g.comp (sweep F e)=j := by
  let m := slide j e (-t)
  have k : m F=0 := by
    unfold m
    rw [v.delta,h,mul_neg,add_neg_cancel]
  have z : ∀ x∈Ideal.span {F}, m x=0 := by
    intro x u
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp u
    rw [map_mul,k,zero_mul]
  let f : hypersurface F →+* A := Ideal.Quotient.lift _ m z
  let g := Polynomial.eval₂RingHom f t
  have c (p : Poly E) : g (Polynomial.C (cut F p))=m p := by
    change Polynomial.eval₂ f t (Polynomial.C _)=_
    rw [Polynomial.eval₂_C]
    exact Ideal.Quotient.lift_mk _ m z
  have x : g Polynomial.X=t := Polynomial.eval₂_X f t
  refine ⟨g,MvPolynomial.ringHom_ext ?_ ?_⟩
  · intro b
    rw [RingHom.comp_apply,sweep_C,c]
    exact slide_C _ _ _ _
  · intro i
    rw [RingHom.comp_apply,sweep_X,map_add,c,map_mul,x,c]
    unfold m
    rw [slide_X,slide_C];ring

lemma injective : Function.Injective (sweep F e) := by
  let K := FractionRing (Poly E)
  let j := algebraMap (Poly E) K
  have i : Function.Injective j := IsFractionRing.injective _ _
  have n := (map_ne_zero_iff _ i).mpr v.nz
  obtain ⟨g,h⟩ := v.cancel j (j F/j (a*d)) (mul_div_cancel₀ _ n).symm
  intro x y t
  apply i
  rw [←h,RingHom.comp_apply,RingHom.comp_apply,t]

set_option maxHeartbeats 1000000 in
lemma moving : sweep F e (a*d)=Polynomial.C (cut F (a*d)) :=
  by unfold sweep;rw [v.fixed];rfl

lemma X_mem : (Polynomial.X : Polynomial (hypersurface F)) ∈ through (A:=Poly E) (B:=Polynomial (hypersurface F)) (sweep F e) (a*d) := by
  refine ⟨1,F,?_⟩
  rw [pow_one,v.moving]
  unfold sweep
  rw [v.delta,RingHom.comp_apply,RingHom.comp_apply,cut_self,map_zero,zero_add]

lemma all (x : Polynomial (hypersurface F)) : x∈through (sweep F e) (a*d) := by
  let S := through (A:=Poly E) (B:=Polynomial (hypersurface F)) (sweep F e) (a*d)
  have kc (b : E) : Polynomial.C (cut F (C b))∈S :=
    sweep_C F e b ▸ through_self _ _ _
  have kx (i) : Polynomial.C (cut F (X i))∈S := by
    have y : sweep F e (X i)∈S := through_self _ _ _
    have t := S.sub_mem y (S.mul_mem v.X_mem (kc (e i)))
    rwa [sweep_X,add_sub_cancel_right] at t
  apply polynomial_full S _ v.X_mem
  intro b
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  change Polynomial.C (cut F p)∈S
  induction p using MvPolynomial.induction_on with
  | C b => exact kc b
  | add p q u w => rw [map_add,map_add];exact S.add_mem u w
  | mul_X p i u => rw [map_mul,map_mul];exact S.mul_mem u (kx i)

theorem factorial : UniqueFactorizationMonoid (hypersurface F) := by
  have hp : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime v.start.ne_zero).mpr v.start
  have h : OnePrime (sweep F e) (a*d) (Polynomial.C (cut F a)) := by
    refine ⟨v.injective,Polynomial.prime_C_iff.mpr v.axis,?_,v.all⟩
    rw [v.moving,map_mul,map_mul]
    exact associated_mul_unit_right _ _ (v.unit.map Polynomial.C)
  exact h.quotient

#print axioms factorial
end Sliding
end
end Three
