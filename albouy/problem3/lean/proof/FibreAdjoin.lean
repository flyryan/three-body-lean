import VelocityFinal

/-! An infinitesimal change nonzero on a new coordinate permits
adjoining that coordinate to an injective subring. -/
namespace Three.RealPhase.Fibre
noncomputable section
open Polynomial
variable {R E : Type*} [CommRing R] [Field E] {j : R →+* E}
  {x : E} {Z : E → E}

lemma eval_diff (d : Law Z) (b : ∀ a, Z (j a)=0) (p : R[X]) :
    Z (eval₂ j x p)=eval₂ j x (derivative p)*Z x := by
  induction p using Polynomial.induction_on with
  | C a => rw [eval₂_C,b,derivative_C,eval₂_zero,zero_mul]
  | add p q h k => rw [eval₂_add,d.add,h,k,map_add,eval₂_add,add_mul]
  | monomial n a h =>
    rw [pow_succ,←mul_assoc,derivative_mul,derivative_X,mul_one,eval₂_mul,d.mul,h,
      eval₂_add]
    simp only [eval₂_mul,eval₂_X,RingHom.id_apply];ring

lemma free_eval [CharZero R] [IsDomain R] (g : Function.Injective j)
    (d : Law Z) (b : ∀ v, Z (j v)=0) (n : Z x≠0) (p : R[X])
    (e : eval₂ j x p=0) : p=0 := by
  by_contra h
  induction z : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    have p0 : p.natDegree≠0 := by
      intro w
      rw [eq_C_of_natDegree_eq_zero w,eval₂_C,map_eq_zero_iff j g] at e
      exact h (by rw [eq_C_of_natDegree_eq_zero w,e,map_zero])
    have u := eval_diff (x:=x) d b p
    rw [e,d.zero] at u
    have q := (mul_eq_zero.mp u.symm).resolve_right n
    have t := natDegree_derivative_lt p0
    have r : derivative p≠0 := fun y => p0 (derivative_eq_zero.mp y)
    exact ih _ (t.trans_eq z) (derivative p) q r rfl

variable {P : Ideal Phase} {S : Subring Phase} {φ : Phase →+* E}

def next (S : Subring Phase) (u : Phase) : Subring Phase :=
  (eval₂RingHom S.subtype u).range

lemma next_le (u : Phase) : S ≤ next S u := by
  intro x h
  exact ⟨C ⟨x,h⟩,eval₂_C _ _⟩

lemma mem_next (u : Phase) : u∈next S u := ⟨X,eval₂_X _ _⟩

lemma fixes_next (d : Law Z) (b : ∀ a∈S, Z (φ a)=0) {u : Phase}
    (h : Z (φ u)=0) : ∀ a∈next S u, Z (φ a)=0 := by
  rintro _ ⟨p,rfl⟩
  change Z (φ (eval₂ S.subtype u p))=0
  rw [hom_eval₂,eval_diff (j:=φ.comp S.subtype) d (fun a => b _ a.property),h,mul_zero]

lemma add_free (g : ∀ x∈S, x∈RingHom.ker φ → x=0)
    (d : Law Z) (b : ∀ a∈S, Z (φ a)=0) {u : Phase} (n : Z (φ u)≠0) :
    ∀ a∈next S u, a∈RingHom.ker φ → a=0 := by
  have i : Function.Injective (φ.comp S.subtype) := by
    intro x y e
    apply Subtype.ext
    exact sub_eq_zero.mp (g _ (S.sub_mem x.property y.property) (by
      rw [RingHom.mem_ker,map_sub];exact sub_eq_zero.mpr e))
  rintro _ ⟨p,rfl⟩ h
  change φ (eval₂ S.subtype u p)=0 at h
  rw [hom_eval₂] at h
  have t := free_eval i d (fun a => b _ a.property) n p h
  rw [t,map_zero]

end
end Three.RealPhase.Fibre
