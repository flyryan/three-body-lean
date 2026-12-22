import IsoCoefficientWeight

/-! Lift the constant parameters and the two inverse distance weights. -/
namespace Three.IsoCoefficient
noncomputable section
open ZPlane LogPole LinePole LineField LineChart IsoDerivative Polynomial
variable {K L : Type*} [Field K] [Field L] {δ : FieldOf K → FieldOf K}
  {ι : K →+* L} {i : FieldOf K →+* L} {ρ : FieldOf (FieldOf K) →+* L}
  {k j h r s : K} {T z : L}


def weightOf (x : K) := scalar K x / coordinate K

lemma ordinary (K : Type*) [Field K] : coordinate K ≠ 0 :=
  (map_ne_zero_iff _ (parameter K).inj).mpr X_ne_zero

lemma shape_map {J : K →+* L} (b : IsoParameters.Shape k j) :
    IsoParameters.Shape (J k) (J j) :=
  ⟨(map_ne_zero_iff _ J.injective).mpr b.nk,(map_ne_zero_iff _ J.injective).mpr b.nj,
    by rw [←map_pow,b.relation,map_sub,map_one,map_pow]⟩

lemma charge_ne (n : r≠0) : weightOf r≠0 :=
  div_ne_zero ((map_ne_zero_iff _ (scalar K).injective).mpr n) (ordinary K)

lemma charge (d : Scale K δ) (r : K) :
    δ (weightOf r) = -weightOf r := by
  rw [weightOf,IsoRatio.quotient d.law (ordinary K),d.radial,d.fixed]
  field_simp [ordinary K]
  ring

theorem input (d : Scale K δ) (b : IsoParameters.Shape k j) (h : K)
    (u : r≠0) (v : s≠0) :
    IsoParameters.Input δ (scalar K k) (scalar K j) (scalar K h) (weightOf r) (weightOf s) :=
  ⟨shape_map b,d.fixed _,d.fixed _,d.fixed _,charge d r,charge d s,charge_ne u,charge_ne v⟩

end
end Three.IsoCoefficient
