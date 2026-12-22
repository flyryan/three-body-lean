import ExitQuarticRemainder

/-! Field version of the two rational integration obstructions. -/
namespace Three.ExitQuartic
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitPole ExitLimitPoly
variable {K : Type} [Field K] [CharZero K] {a b h u v w : K}
  {E : Type} [Field E] {D : E → E} {s x : E} {i : K →+* E} {j : FieldOf K →+* E}


variable [IsAlgClosed K] (q : Param i s j)
  (l : Law D) (d : D s=1) (c : ∀ a,D (i a)=0)
include q l d c

theorem rational (z : x∈j.fieldRange) (n : a≠0)
    (g : (s^2+i a^2)*D x=i u) : u=0 := by
  apply ExitLimitPoly.scalar l (ι:=j) (by rw [q.X,d]) (fun r=>by rw [q.const,c])
    (Q_simple 0 n) z (Q_degree _ _).ge
  simp only [Q,map_add,map_pow,map_zero,add_zero,q.X,q.const]
  exact g

theorem mixed (z : x∈j.fieldRange) (r : sep a b h)
    (e : (s^2+i a^2)*((s+i h)^2+i b^2)*D x -
      (s*((s+i h)^2+i b^2) + (s+i h)*(s^2+i a^2))*x =
        (s^2+i a^2)*(i u+i v*s+i w*s^2)) :
    allowed a b h u v w := by
  have y : law (polyMap j) D 1 (Q a 0*Q b h) (Q a 0*three u v w) x := by
    rw [law,derivative_mul,Q_deriv,Q_deriv]
    simp only [Q,three,map_mul,map_add,map_zero,map_ofNat,map_pow,q.X,q.const,Nat.cast_one]
    linear_combination 2*e
  obtain ⟨B,_,b⟩ := ExitPole.polynomial l (by rw [q.X,d]) (fun a=>by rw [q.const,c])
    (product_simple r) z y
  rw [Nat.cast_one,one_mul] at b
  exact remainder r b

end
end Three.ExitQuartic
