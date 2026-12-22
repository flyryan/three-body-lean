import RatioShapeFactors

/-! The two-body pole fixes all three limiting coefficients. -/
namespace Three.RatioShape
noncomputable section
open Polynomial RatioLocal
variable {E : Type*} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r α β γ p q h t : E} {A B C U L M N P Q R V W δ η T a₀ b₀ c₀ d₀ δ₀ : E} {g : Clock D s}


lemma Limits.twist_value (z : Limits g c η a d A C δ c₀ a₀ δ₀) :
    at0 g (twist D η C δ) (-3) := by
  obtain ⟨_,m⟩:=z.minus
  have h:=(((z.rate.mul m).add z.split.diff).sub ((digit g).2.2.1.mul z.split)).div
    z.split z.split_ne
  unfold twist
  convert h using 1
  have :=z.split_ne
  field_simp
  ring

omit [CharZero E] in
lemma first_value (hc : at0 g c c₀) (he : at0 g η 0) (ht : at0 g T (-3)) :
    at0 g (first D c η T) (60*(1-c₀^2)) := by
  obtain ⟨o,t,_,f,_⟩:=digit g
  have b:=o.sub (hc.pow 2)
  have h:=(he.pow 2).add ((f.mul b).mul ((ht.diff.sub (t.mul ht)).add (ht.pow 2)))
  unfold first
  convert h.sub (((f.mul hc).mul he).mul ht) using 1
  ring

omit [CharZero E] in
lemma Limits.middle_value (z : Limits g c η a d A C δ c₀ a₀ δ₀) :
    at0 g (middle D c η a d A) (12*(1-c₀^2)*a₀) := by
  obtain ⟨o,t,r,f,u⟩:=digit g
  obtain ⟨_,j⟩:=z.left
  obtain ⟨_,k⟩:=z.right
  have b:=o.sub (z.shape.pow 2)
  have l:=z.rate.mul ((t.mul (j.add k)).add ((u.mul z.shape).mul z.plus))
  unfold middle
  convert l.sub ((f.mul b).mul (z.plus.diff.sub (r.mul z.plus))) using 1
  ring

omit [CharZero E] in
lemma Limits.last_value (z : Limits g c η a d A C δ c₀ a₀ δ₀) :
    at0 g (last c δ A) (3*(1-c₀^2)*a₀^2) := by
  obtain ⟨o,_,_,f,_⟩:=digit g
  unfold last
  convert (z.split.pow 2).add ((f.mul (o.sub (z.shape.pow 2))).mul (z.plus.pow 2)) using 1
  rw [z.balance]
  ring

end
end Three.RatioShape
