import TurnFieldAction

/-! The swapped rational presentation contains every element of the original field. -/
namespace Three.TurnField
noncomputable section
open LogPole LinePole ZPlane LineChart IsoDerivative Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}


def inside (φ : (FieldOf K)[X] →+* E) : K →+* E :=
  (φ.comp C).comp (scalar K)

def radius (φ : (FieldOf K)[X] →+* E) := φ (C (coordinate K))

variable {i : FieldOf K →+* E} {ρ : FieldOf (FieldOf K) →+* E}

omit [CharZero K] [CharZero E] in
theorem free (t : LineField.Chart φ D Z δ) (s : Scale K δ) :
    LineChart.Free (inside φ) (radius φ) (φ X) := by
  have x : coordinate K≠0:=(map_ne_zero_iff _ (parameter K).inj).mpr X_ne_zero
  refine ⟨Z,D,t.dy,t.dx,?_,fun c=>(t.value (scalar K c)).1,?_,t.variable.2,?_⟩
  · intro c
    rw [inside,RingHom.comp_apply,RingHom.comp_apply,(t.value _).2,s.fixed,map_zero,map_zero]
  · rw [radius,(t.value _).2,s.radial]
    exact (map_ne_zero_iff _ t.inj).mpr (C_ne_zero.mpr x)
  rw [t.variable.1]
  exact one_ne_zero

omit [CharZero K] [CharZero E] in
theorem onto (t : Parameter φ) (l : Placed (inside φ) (radius φ) (φ X) i ρ) :
    Function.Surjective ρ := by
  have f:SquareClasses.FieldInside ρ.range:=field_image ρ
  have x:φ X∈ρ.range:=⟨_,(l.upper _).trans l.origin⟩
  have z:radius φ∈ρ.range:=⟨_,l.main⟩
  have c (k:K):inside φ k∈ρ.range:=⟨_,(l.upper _).trans (l.lower k)⟩
  have cover (p:FieldOf K):φ (C p)∈ρ.range := by
    obtain ⟨a,b,n,e⟩:=(parameter K).cover p
    have poly (g : K[X]):φ (C (put K g))∈ρ.range := by
      induction g using Polynomial.induction_on' with
      | add a b u v => rw [map_add,map_add,map_add];exact ρ.range.add_mem u v
      | monomial n a =>
        rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
        exact ρ.range.mul_mem (c _) (ρ.range.pow_mem z _)
    obtain ⟨r,v,w⟩:=f _ (poly b) ((map_ne_zero_iff _ t.inj).mpr (C_ne_zero.mpr n))
    have h:=ρ.range.mul_mem (poly a) v
    rwa [←e,map_mul,map_mul,mul_assoc,w,mul_one] at h
  exact t.generate f x cover

omit [CharZero K] [CharZero E] in
theorem swap_parameter (t : Parameter φ)
    (l : Placed (inside φ) (radius φ) (φ X) i ρ) :
    Parameter (ρ.comp (put (FieldOf K))) := by
  refine ⟨ρ.injective.comp (parameter (FieldOf K)).inj,?_⟩
  intro x
  obtain ⟨y,rfl⟩:=onto t l x
  obtain ⟨p,q,n,e⟩:=(parameter (FieldOf K)).cover y
  exact ⟨p,q,(map_ne_zero_iff _ ρ.injective).mpr n,
    by rw [RingHom.comp_apply,RingHom.comp_apply,←map_mul,e]⟩

end
end Three.TurnField
