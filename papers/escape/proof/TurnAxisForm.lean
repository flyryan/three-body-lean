import TurnChartFinal

/-! The extra inverse-square term in the turning chart. -/
namespace Three.TurnAxis
noncomputable section
open TurnField TurnRead TurnTest TurnProject IsoCover IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p : K[X]}
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : K}


def gap (φ : K[X] →+* E) (A : E) (σ : K) := A-φ (C σ)
def spin (φ : K[X] →+* E) (A : E) (σ B : K) := φ (C B)/(gap φ A σ)^2
def full (φ : K[X] →+* E) (A F : E) (h σ B : K) := φ (C h)+F+spin φ A σ B
def part (φ : K[X] →+* E) (A F : E) (σ B : K) := A*F+φ (C σ)*spin φ A σ B

structure Axis (δ : K → K) (a b h u v r s σ B w : K) : Prop extends IsoCover.Fixed δ a b h u v r s where
  fixed : δ σ=0
  scaling : δ B= -2*B
  rotating : B≠0
  mark : σ≠0
  point : w≠0
  still : δ w=0
  root : IsoCover.read a b w=σ
  gap1 : IsoCover.read a b 1≠σ
  gap2 : IsoCover.read a b (-1)≠σ

omit [CharZero K] [CharZero E] in
theorem square (n : gap φ A σ≠0) (B : K) :
    (gap φ A σ)^2*spin φ A σ B=φ (C B) :=
  mul_div_cancel₀ _ (pow_ne_zero 2 n)

theorem shift_value (t : LineField.Chart φ D Z δ) (j : w≠0) (a b σ : K) :
    Value (place t w) (gap φ (base φ a b) σ) (IsoCover.read a b w-σ) :=
  (at_base t j a b).sub (at_c t w σ)

end
end Three.TurnAxis
