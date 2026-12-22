import RatioShapeResidue

/-! Local obstruction using only the residues of the force matrix. -/
namespace Three.RatioShape
noncomputable section
open Polynomial RatioLocal
variable {E : Type*} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r α β γ p q h t : E} {A B C U L M N P Q R V W δ η T a₀ b₀ c₀ d₀ δ₀ : E} {g : Clock D s}


theorem Limits.impossible (z : Limits g c η a d A C δ c₀ a₀ δ₀)
    (t : T=twist D η C δ) (v : D V=A+(1+T)*V)
    (i : equation D c η a d A δ T V) : False := by
  subst T
  have k:=(digit g).1.add z.twist_value
  rw [show (1:E)+ -3= -2 by ring] at k
  exact RatioConflict.impossible (first_value z.shape z.rate z.twist_value) z.middle_value
    z.last_value z.plus k z.sum_ne z.spread v i

end
end Three.RatioShape
