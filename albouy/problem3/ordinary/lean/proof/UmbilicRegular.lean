import UmbilicOrder

/-! At a moving scalar t, the ring of polynomials over the constants
of a derivation does not contain its inverse. This persists when a
finite number of square roots are adjoined. -/
namespace Three.Umbilic.Pole
noncomputable section
open Polynomial SquareClasses Symmetry

variable {E : Type} [Field E] {t a : E} {D : E → E}
  {R : Subring E}

def constants (d : Law D) : Subring E where
  carrier := {a | D a=0}
  one_mem' := d.one
  zero_mem' := d.zero
  neg_mem' := by intro x k; change D x=0 at k;change D (-x)=0;rw [d.neg,k,neg_zero]
  add_mem' := by
    intro x y k v
    change D x=0 at k
    change D y=0 at v
    change D (x+y)=0
    rw [d.add,k,v,zero_add]
  mul_mem' := by
    intro x y k v
    change D x=0 at k
    change D y=0 at v
    change D (x*y)=0
    rw [prodD d,k,v,zero_mul,mul_zero,zero_add]

def Regular (D : E → E) (t : E) (R : Subring E) :=
  (∀ a, D a=0 → a∈R) ∧ t∈R ∧ ∀ u∈R, t*u≠1

variable [CharZero E] in
lemma initial (d : Law D) (k : D t≠0) : Regular D t (Gram.more (constants d) t) := by
  refine ⟨fun a i => Gram.sub t (show a∈constants d from i),Gram.mem _,?_⟩
  rintro _ ⟨p,rfl⟩ h
  let S := constants d
  have b : eval₂ S.subtype t (X*p-1)=0 := by
    rw [eval₂_sub,eval₂_mul,eval₂_X,eval₂_one]
    exact sub_eq_zero.mpr h
  have u := RealPhase.Fibre.free_eval (j:=S.subtype) Subtype.val_injective d
    (fun a => a.property) k _ b
  have w := congrArg (Polynomial.eval (0:S)) (sub_eq_zero.mp u)
  simp only [eval_mul,eval_X,zero_mul,eval_one] at w
  exact zero_ne_one w

lemma extend (w : Regular D t R) (s : a*a∈R) :
    Regular D t (root R a s) := by
  refine ⟨fun u i => old_mem s (w.1 u i),old_mem s w.2.1,?_⟩
  rintro _ ⟨u,h,v,k,rfl⟩ z
  apply w.2.2 (u+u-t*(u*u-v*v*(a*a)))
    (R.sub_mem (R.add_mem h h) (R.mul_mem w.2.1 (R.sub_mem (R.mul_mem h h) (R.mul_mem (R.mul_mem k k) s))))
  linear_combination (1-t*(u-v*a))*z

end
end Three.Umbilic.Pole
