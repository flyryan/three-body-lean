import SweepLift

/-! A nonzero rational function that is defined and zero at one
real snapshot admits a derivative with value one at the generic point. -/
namespace Three.RealPhase.Sway
noncomputable section
variable {E : Type} [Field E] (φ : Phase →+* E) (ψ : Phase →+* ℝ)

/-- Rational expressions with a denominator that remains nonzero
under the specified real specialization. -/
def smoothAt : Subring E where
  carrier := {z | ∃ a b : Phase, ψ b≠0 ∧ z*φ b=φ a}
  zero_mem' := ⟨0,1,by simp,by simp⟩
  one_mem' := ⟨1,1,by simp,by simp⟩
  add_mem' := by
    rintro z w ⟨a,b,u,k⟩ ⟨c,d,v,l⟩
    exact ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_ne_zero u v,
      by rw [map_add,map_mul,map_mul,map_mul,←k,←l];ring⟩
  neg_mem' := by
    rintro z ⟨a,b,u,k⟩
    exact ⟨-a,b,u,by rw [neg_mul,k,map_neg]⟩
  mul_mem' := by
    rintro z w ⟨a,b,u,k⟩ ⟨c,d,v,l⟩
    exact ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero u v,
      by rw [map_mul,map_mul,←k,←l];ring⟩

variable {φ ψ}
theorem separate_at [CharZero E] (e : RingHom.ker φ≤RingHom.ker ψ)
    (b : ∀ r, ψ (sc r)=r) {u v : Phase}
    (g : ψ v≠0) (m : ψ u=0) (w : φ u≠0) :
    ∃ Z : E → E, Law Z ∧ (∀ r, Z (φ (sc r))=0) ∧ Z (φ u/φ v)=1 := by
  let B := smoothAt φ ψ
  have a : φ v≠0 := fun z => g (e z)
  let K := φ.comp sc
  have h (r) : K r∈B := ⟨sc r,1,by simp,by rw [map_one,mul_one];rfl⟩
  let c : ℝ →+* B := K.codRestrict B h
  let t : B := ⟨φ u/φ v,u,v,g,div_mul_cancel₀ _ a⟩
  have j : t≠0 := fun k => div_ne_zero w a (congrArg Subtype.val k)
  have dense : ∀ x∈c.range, t ∣ x → x=0 := by
    rintro _ ⟨r,rfl⟩ ⟨y,k⟩
    obtain ⟨x,d,l,i⟩ := y.property
    have p : φ (sc r)=(φ u/φ v)*y.val := congrArg Subtype.val k
    have z : φ (sc r*v*d-u*x)=0 := by
      rw [map_sub,map_mul,map_mul,map_mul,p,←i]
      field_simp
      ring
    have q : ψ (sc r*v*d-u*x)=0 := e z
    rw [map_sub,map_mul,map_mul,map_mul,m,zero_mul,sub_zero,b] at q
    rw [((mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_right l)).resolve_right g),map_zero]
  obtain ⟨Z,d,o,y⟩ := separate B.subtype Subtype.val_injective c.range t t j (dvd_refl _) dense
  exact ⟨Z,d,fun r => o (c r) ⟨r,rfl⟩,y⟩

end
end Three.RealPhase.Sway
