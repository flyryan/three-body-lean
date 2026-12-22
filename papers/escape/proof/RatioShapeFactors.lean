import RatioConflictFinal

/-! Rescaling the radial constraint by powers of the changing side. -/
namespace Three.RatioShape
noncomputable section
open Polynomial RatioLocal
variable {E : Type*} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r α β γ p q h t : E} {A B C U L M N P Q R V W δ η T a₀ b₀ c₀ d₀ δ₀ : E} {g : Clock D s}


def twist (D : E → E) (η C δ : E) := (η*C+D δ-3*δ)/δ

def first (D : E → E) (c η T : E) :=
  η^2+4*(1-c^2)*(D T-2*T+T^2)-4*c*η*T

def middle (D : E → E) (c η a d A : E) :=
  η*(2*(a+d)+6*c*A)-4*(1-c^2)*(D A-3*A)

def last (c δ A : E) := δ^2+4*(1-c^2)*A^2

def equation (D : E → E) (c η a d A δ T V : E) :=
  first D c η T * V^2 + middle D c η a d A * V + last c δ A=0

structure Limits (g : Clock D s) (c η a d A C δ c₀ a₀ δ₀ : E) : Prop where
  shape : at0 g c c₀
  rate : at0 g η 0
  left : ∃ z, at0 g a z
  right : ∃ z, at0 g d z
  plus : at0 g A a₀
  minus : ∃ z, at0 g C z
  split : at0 g δ δ₀
  sum_ne : a₀ ≠ 0
  split_ne : δ₀ ≠ 0
  spread : 1-c₀^2 ≠ 0
  balance : δ₀^2= -(1-c₀^2)*a₀^2

omit [CharZero E] in
lemma digit (g : Clock D s) :
    at0 g (1:E) 1 ∧ at0 g (2:E) 2 ∧ at0 g (3:E) 3 ∧ at0 g (4:E) 4 ∧ at0 g (6:E) 6 := by
  refine ⟨at0.const g g.law.one,?_,?_,?_,?_⟩
  · simpa using at0.nat g 2
  · simpa using at0.nat g 3
  · simpa using at0.nat g 4
  · simpa using at0.nat g 6

end
end Three.RatioShape
