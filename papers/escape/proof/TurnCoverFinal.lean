import TurnCoverHigh

/-! All-degree recurrence exclusion on both signed rotation charts. -/
namespace Three.TurnCover
noncomputable section
open TurnField TurnRead TurnProject TurnAxis IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : (FieldOf K)[X] →+* E} {D Z : E → E} {δ : FieldOf K → FieldOf K} 
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E} {p : (FieldOf K)[X]}
  {a b h u v r s w σ B : FieldOf K}


theorem impossible (t : LineField.Chart φ D Z δ) (l : IsoDerivative.Scale K δ)
    (m : Axis δ a b h u v r s σ B w) (n : 0<N) :
    ¬Recurrence D (IsoResidue.along D Z (IsoCover.base φ a b))
      (solution φ a b h u v r s σ B) N c := by
  intro o
  obtain ⟨j,d⟩:=TurnAxis.ends t m
  have q:=axis_gap t m
  have z:=IsoCover.fixed_base t m.da m.db
  have f:=IsoCover.homogeneity t m.toFixed
  have b₀:=(IsoCover.at_base t one_ne_zero a b).ne m.base1
  exact TurnChart.impossible t l (TurnAxis.conditions t m) z b₀ q m.dh m.rotating (square q B) f
    (weight t q z m.fixed m.scaling) (exact_along t q z m.fixed m.scaling m.dh f)
    (support t q m.rotating _ h) j d (positions t l m o)
    (mul_ne_zero m.origin m.altitude) n o

end
end Three.TurnCover
