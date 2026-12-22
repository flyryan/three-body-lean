import TurnRationalFinal

/-! The radial and angular expressions used in the obstruction. -/
namespace Three.TurnCover
noncomputable section
open TurnField TurnRead TurnProject TurnAxis IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : (FieldOf K)[X] →+* E} {D Z : E → E} {δ : FieldOf K → FieldOf K} 
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E} {p : (FieldOf K)[X]}
  {a b h u v r s w σ B : FieldOf K}


def solution (φ : (FieldOf K)[X] →+* E) (a b h u v r s σ B : FieldOf K) :=
  full φ (IsoCover.base φ a b) (IsoCover.field φ u v r s) h σ B

def angular (φ : (FieldOf K)[X] →+* E) (a b σ : FieldOf K) :=
  gap φ (IsoCover.base φ a b) σ

def scaled (φ : (FieldOf K)[X] →+* E) (a b u v r s σ : FieldOf K) :=
  angular φ a b σ*(radius φ*IsoCover.field φ u v r s)

def allowed (φ : (FieldOf K)[X] →+* E) (Z : E → E) (a b : FieldOf K) (x : E) :=
  TurnTest.reads_zero φ Z (IsoCover.base φ a b) x

omit [CharZero K] [CharZero E] in
theorem radius_unit (j : Prime p) :
    radius φ∈atPrime φ j ∧ (radius φ)⁻¹∈atPrime φ j := by
  refine ⟨image φ j _,?_⟩
  rw [show radius φ=(φ.comp C) (coordinate K) from rfl,←map_inv₀]
  exact image φ j _

end
end Three.TurnCover
