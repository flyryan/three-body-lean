import LineFieldFinal

/-! Removing polynomial derivatives from the second coefficient equation. -/
namespace Three.LineResidue
noncomputable section
open ZPlane LinePole LineField LogPole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {D Z : E → E} {a u v r h p H P Q L n x y : E} {N : ℕ} {c : ℕ → E}


omit [CharZero E] in
lemma inv (d : Law D) (k : u ≠ 0) : D u⁻¹ = -(D u)*u⁻¹^2 := by
  have g := prodD d u u⁻¹
  rw [mul_inv_cancel₀ k,d.one] at g
  apply mul_left_cancel₀ k
  rw [mul_left_comm u (-(D u)),sq,←mul_assoc u,mul_inv_cancel₀ k,one_mul]
  linear_combination -g

lemma half (d : Law D) : D ((2:E)⁻¹) = 0 := by
  rw [inv d (by norm_num),show (2:E) = 1+1 by norm_num,d.add,d.one]
  ring

lemma energy (d : Law D) (j : D P = L - n*Z H)
    (k : D Q = (L-(n-2)*Z H)*P-H*Z P) :
    D (Q - (2:E)⁻¹*P^2) = 2*Z H*P-H*Z P := by
  rw [d.sub,k,prodD d,half d,powerD d,j]
  ring

omit [CharZero E] in
lemma expand (g : Law Z) (i : Z a = 0) (j : Z r = 0) (l : Z n = 0)
    (t : Z v = a*v^2) (b : H = r*v+h) (f : P = n*a*r*v+p) :
    2*Z H*P-H*Z P =
    n*a^2*r^2*v^3 + (2*a*r*p-n*a^2*r*h)*v^2 +
      r*(2*n*a*Z h-Z p)*v + (2*Z h*p-h*Z p) := by
  rw [b,f,g.add,g.add,prodD g,prodD g,prodD g,prodD g,i,j,l,t]
  ring

end
end Three.LineResidue
