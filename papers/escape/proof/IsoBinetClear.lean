import IsoBinetSides

/-! The weighted derivatives clear both denominators at w=0. -/
namespace Three.IsoBinet
noncomputable section
open IsoOrder
variable {E : Type*} [Field E] {D : E → E} {v z b R t κ c L w A q : E}


lemma clear_two (d : Law D) (w A : E) :
    weight D w 2 (w^2*A)=w^3*D A := by
  rw [weight,prodD d,sq,prodD d]
  ring

lemma clear_three (d : Law D) (w A : E) :
    weight D w 3 (w^3*A)=w^4*D A := by
  rw [weight,prodD d,show w^3=w*w*w by ring,prodD d,prodD d]
  ring

lemma scale (d : Law D) (k : D w=1-c*w^2)
    (j : w*v=1) (κ A : E) :
    IsoOrder.force D w c κ (w^2*A)=w^6*raw D v c κ A := by
  unfold IsoOrder.force
  dsimp only
  rw [clear_two d,clear_three d,obstruction,raw,k]
  have g : w^2*v^2=1:=by rw [←mul_pow,j,one_pow]
  linear_combination 24*w^5*A*D A*j-8*(1+κ)*w^4*A^2*g

theorem scale_balance (d : Law D) (k : D w=1-c*w^2)
    (j : w*v=1) (a : (1+4*c)^2*A^7=4*(raw D v c κ A)^2) :
    balance D w c κ (w^2*A) := by
  rw [balance,scale d k j]
  linear_combination w^14*a

end
end Three.IsoBinet
