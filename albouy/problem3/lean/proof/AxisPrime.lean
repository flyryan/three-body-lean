import Slide

/-! Retracting onto a hyperplane tests primality of its section of
a hypersurface in the original polynomial ring. -/
namespace Three
noncomputable section
open MvPolynomial

section ring
variable {E : Type} [Field E] {F a p : Poly E} {f : Poly E →+* Poly E}

lemma cut_dvd {x y : Poly E} :
    cut F x ∣ cut F y ↔ ∃ r, F ∣ y-x*r := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨r,cut_zero.mp (by rw [map_sub,map_mul,sub_eq_zero];exact h)⟩
  · rintro ⟨r,h⟩
    have t := cut_zero (F:=F) |>.mpr h
    rw [map_sub,map_mul,sub_eq_zero] at t
    exact ⟨_,t⟩

lemma axis_iff (s : f a=0) (k : (cut a).comp f=cut a) (p : Poly E) :
    cut F a ∣ cut F p ↔ f F ∣ f p := by
  constructor
  · intro h
    obtain ⟨r,d⟩ := cut_dvd.mp h
    simpa only [map_sub,map_mul,s,zero_mul,sub_zero] using map_dvd f d
  · rintro ⟨y,h⟩
    have e (t : Poly E) : cut a (f t)=cut a t := DFunLike.congr_fun k t
    have u : a∣p-F*y := cut_zero.mp (by
      rw [map_sub,map_mul,←e p,h,map_mul,e,sub_self])
    obtain ⟨z,t⟩ := u
    exact cut_dvd.mpr ⟨z,y,by linear_combination t⟩

lemma axis_prime (s : f a=0) (k : (cut a).comp f=cut a)
    (n : cut F a≠0) (h : Prime (f F)) : Prime (cut F a) := by
  refine ⟨n,?_,?_⟩
  · intro u
    have v := (axis_iff (F:=F) s k 1).mp u.dvd
    rw [map_one] at v
    exact h.not_isUnit (isUnit_of_dvd_unit v isUnit_one)
  intro x y j
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
  change cut F a∣cut F p ∨ cut F a∣cut F q
  rw [axis_iff s k,axis_iff s k,←h.dvd_mul,←map_mul,←axis_iff s k,map_mul]
  exact j
end ring

section plane
variable {E : Type} [Field E]

def flatten (a : Poly E) (r : Vel E) : Poly E →+* Poly E :=
  slide (RingHom.id _) r (-a)

lemma flat_C (a : Poly E) (r : Vel E) (c : E) : flatten a r (C c)=C c :=
  slide_C (RingHom.id _) r _ _

lemma flat_X (a : Poly E) (r : Vel E) (i) :
    flatten a r (X i)=X i-a*C (r i) := by
  rw [flatten,slide_X,RingHom.id_apply,RingHom.id_apply,neg_mul,sub_eq_add_neg]

lemma flat_mod (a : Poly E) (r : Vel E) :
    (cut a).comp (flatten a r)=cut a := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,flat_C]
  · intro i
    rw [RingHom.comp_apply,flat_X,map_sub,map_mul,cut_self,zero_mul,sub_zero]

lemma flat_at {a : Poly E} {x : Vel E} (h : eval x a=0) (r : Vel E) (p : Poly E) :
    eval x (flatten a r p)=eval x p := by
  have e : (eval x).comp (flatten a r)=eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,flat_C]
    · intro i
      rw [RingHom.comp_apply,flat_X,map_sub,map_mul,h,zero_mul,sub_zero]
  exact DFunLike.congr_fun e p

lemma flat_weight {a : Poly E} (h : Hom 1 a) (r : Vel E) (i) :
    Hom 1 (flatten a r (X i)) := by
  rw [flat_X,mul_comm]
  exact (show Hom 1 (X i:Poly E) from isHomogeneous_X _ _).sub (h.C_mul _)

lemma axis_nz {F a : Poly E} (p : 2≤F.totalDegree) (d : Hom 1 a) (z : a≠0) :
    cut F a≠0 := by
  intro e
  obtain ⟨y,t⟩ := cut_zero.mp e
  have q := t.symm.trans_ne z
  have v := d.totalDegree_le
  rw [t,totalDegree_mul_of_isDomain (left_ne_zero_of_mul q) (right_ne_zero_of_mul q)] at v
  omega

end plane
end
end Three
