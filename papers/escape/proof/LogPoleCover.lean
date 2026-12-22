import LogPoleReduced

/-! Clearing denominators coefficientwise extends to whole polynomials. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {A : Type*} [CommRing A] [IsDomain A] {D : A → A} {S T : Subring A}
  {u v x y f a b c z t : A}


def cleared (S : Subring A) (a : u∈S) : Subring A where
  carrier := {x | Clears S u x}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  neg_mem' := by
    rintro x ⟨n,p⟩
    exact ⟨n,by rw [mul_neg];exact S.neg_mem p⟩
  add_mem' := by
    rintro x y ⟨n,p⟩ ⟨m,q⟩
    refine ⟨n+m,?_⟩
    rw [mul_add,pow_add,mul_right_comm,mul_assoc (u^n) (u^m) y]
    exact S.add_mem (S.mul_mem p (S.pow_mem a m)) (S.mul_mem (S.pow_mem a n) q)
  mul_mem' := by
    rintro x y ⟨n,p⟩ ⟨m,q⟩
    refine ⟨n+m,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact S.mul_mem p q

omit [IsDomain A] in
lemma immediate (h : x∈S) : Clears S u x := ⟨0,by rwa [pow_zero,one_mul]⟩

end
end Three.LogPole
