import LineMinimalFinal

/-! The rational parameter and its embedding into any field with a freely varying value -/
namespace Three.LineChart
noncomputable section
open ZPlane LinePole LineField Polynomial
variable {k K E L : Type*} [Field k] [Field K] [Field E] [Field L] {j : K →+* L} {x z : L} {D Z U V : L → L} {φ : K[X] →+* E}


abbrev FieldOf (K : Type*) [Field K] := FractionRing K[X]
def put (K : Type*) [Field K] := algebraMap K[X] (FieldOf K)
def scalar (K : Type*) [Field K] := (put K).comp C
def coordinate (K : Type*) [Field K] := put K X

theorem parameter (K : Type*) [Field K] : Parameter (put K) := by
  have h : Function.Injective (put K) := IsFractionRing.injective _ _
  refine ⟨h,fun t => ?_⟩
  obtain ⟨a,b,v,i⟩ := IsFractionRing.div_surjective K[X] t
  have g := (map_ne_zero_iff _ h).mpr (nonZeroDivisors.ne_zero v)
  exact ⟨a,b,g,by rw [←i]; exact div_mul_cancel₀ _ g⟩

theorem embed (u : ¬AlgebraicOver j x) :
    ∃ a : FieldOf K →+* L, (∀ c, a (scalar K c) = j c) ∧ a (coordinate K) = x := by
  let f := eval₂RingHom j x
  have i : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun p h => by_contra fun e => u ⟨p,e,h⟩
  refine ⟨fraction i,?_,?_⟩
  · intro c
    rw [scalar,RingHom.comp_apply,put,fraction.of]
    change eval₂ j x (C c) = j c
    rw [eval₂_C]
  rw [coordinate,put,fraction.of]
  exact eval₂_X j x

end
end Three.LineChart
