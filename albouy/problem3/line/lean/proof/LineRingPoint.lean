import LineRingUnits

/-! The restriction to the coefficient field appears explicitly in the point. -/
namespace Three.LineRing
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero E] {i : K →+* E} {x y z : E} {S : Subring E}


omit [CharZero E] in
theorem from_DVR (S : Subring E) [IsDiscreteValuationRing S] (i : K →+* E)
    (constants : ∀ k, i k∈S)
    (cover : ∀ x : E, ∃ a b : S, b ≠ 0 ∧ x*(b:E)=(a:E)) :
    ∃ P : LineValue.Point K E, P.S = S ∧ P.i = i := by
  obtain ⟨u,p⟩ := IsDiscreteValuationRing.exists_irreducible S
  have L : Local S (u:E) :=
    ⟨u.property,fun h => p.ne_zero (Subtype.ext h),
      fun h => p.not_isUnit ((unit_iff p.ne_zero).mpr h),
      fun h => dichotomy p h,clear p cover,by
        intro n
        simpa using constants (((n:K)+1)⁻¹)⟩
  exact ⟨⟨S,u,i,L,constants⟩,rfl,rfl⟩

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra A E]
omit [CharZero E] in
theorem covered [IsFractionRing A E] (S : Subring E)
    (a : ∀ y : A, algebraMap A E y ∈ S) (x : E) :
    ∃ b c : S, c ≠ 0 ∧ x*(c:E)=(b:E) := by
  obtain ⟨b,c,h,rfl⟩ := IsFractionRing.div_surjective A x
  have k := (map_ne_zero_iff _ (IsFractionRing.injective A E)).mpr (nonZeroDivisors.ne_zero h)
  exact ⟨⟨_,a b⟩,⟨_,a c⟩,fun t => k (congrArg Subtype.val t),div_mul_cancel₀ _ k⟩

end
end Three.LineRing
