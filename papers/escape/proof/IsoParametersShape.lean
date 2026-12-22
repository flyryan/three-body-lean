import IsoCoverFinal

/-! Normalizing the width and altitude and locating the two ordinary poles. -/
namespace Three.IsoParameters
noncomputable section
open IsoCover LinePole LogPole LineField Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {x y : E} {N : ℕ} {c : ℕ → E} {k j h r s : K}


def shift (k j : K) := (k^2+1)/j^2
def scale (k j : K) := k/j^2
def plus (k j : K) := -k+j
def minus (k j : K) := -k-j

def coordinate (φ : K[X] →+* E) (k j : K) : E :=
  IsoCover.base φ (shift k j) (scale k j)

def energy (φ : K[X] →+* E) (k j h r s : K) : E :=
  φ (C h) + (φ (C r) / (coordinate φ k j+1) + φ (C s) / (φ X-(φ X)⁻¹))

structure Shape (k j : K) : Prop where
  nk : k≠0
  nj : j≠0
  relation : j^2=k^2-1

variable (g : Shape k j)
include g

omit [CharZero K] in
lemma Shape.product : plus k j * minus k j = 1 := by
  unfold plus minus
  linear_combination -g.relation

lemma Shape.distinct : plus k j ≠ minus k j := by
  intro e
  unfold plus minus at e
  apply g.nj
  linear_combination e/2

omit [CharZero K] in
lemma Shape.regular : k≠1 ∧ k≠-1 := by
  have m := pow_ne_zero 2 g.nj
  constructor <;> intro v <;> apply m <;> rw [g.relation,v] <;> ring

omit [CharZero K] in
lemma Shape.poles : plus k j ≠ 0 ∧ minus k j ≠ 0 := by
  have h:=g.product
  exact ⟨left_ne_zero_of_mul (h.symm ▸ one_ne_zero),right_ne_zero_of_mul (h.symm ▸ one_ne_zero)⟩

omit [CharZero K] in
lemma Shape.nonzero : scale k j ≠ 0 := div_ne_zero g.nk (pow_ne_zero 2 g.nj)
end
end Three.IsoParameters
