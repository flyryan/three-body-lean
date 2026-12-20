import LineAdjoinSplit

/-! The same parameter embedding into an intermediate field. -/
namespace Three.LineAdjoin
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x A B : E} {D T : E → E} {i : K →+* E} {j : FieldOf K →+* E}


variable (S : IntermediateField j.fieldRange E)

def localMap (S : IntermediateField j.fieldRange E) : FieldOf K →+* S :=
  (algebraMap j.fieldRange S).comp j.rangeRestrictField

def embedding (S : IntermediateField j.fieldRange E) : S →+* E :=
  S.val.toRingHom

omit [CharZero E] [CharZero K] in
theorem base : LineConjugates.Base j.fieldRange (localMap S) := by
  intro x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨j.rangeRestrictField y,rfl⟩
  rintro ⟨⟨w,y,rfl⟩,rfl⟩
  exact ⟨y,rfl⟩

omit [CharZero E] [CharZero K] in
theorem coordinate_eq (m : Param i s j) :
    embedding S (localMap S (coordinate K))=s := m.var

omit [CharZero E] [CharZero K] in
theorem constant_eq (m : Param i s j) (x : K) :
    embedding S (localMap S (scalar K x))=i x := m.base x

omit [CharZero E] [CharZero K] in
theorem parameter : Param ((localMap S).comp (scalar K)) (localMap S (coordinate K))
    (localMap S) := ⟨fun _ => rfl,rfl⟩

end
end Three.LineAdjoin
