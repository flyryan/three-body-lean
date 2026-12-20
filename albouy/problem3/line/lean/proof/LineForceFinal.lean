import LineForceFirst

/-! The only remaining small branch is tied to an explicit mass resonance at the third wall. -/
namespace Three.LineForce
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {s z A B x : E} {a b c : K}


theorem far (l : Law D) (h : D s=1) (n : s≠0)
    (u : Data P (logD D (1+s)) (1+s))
    (sys : LineValue.System D x A B (LineBalance.first (P.i a) (P.i b) (P.i c) s)
      (turn (P.i a) (P.i b) (P.i c) s)) (d : a+c≠0) :
    (∃ X : K, Reading P (logD D (1+s)) (1+s) ((1+s)*B) (2*(a+c)) X
      (-4*b-c*(X+2*c)/(a+c))) ∨
    (a-c)*(5*a-4*b+5*c)=0 ∧
      Reading P (logD D (1+s)) (1+s) ((1+s)*B) ((a+c)/2) (-c)
        (7*b/2+c^2/(2*(a+c))) := by
  obtain ⟨_,_,r⟩ := outer u.vanish u.nz b d
  rw [show 1+s-1=s by ring] at r
  have k : D (1+s)=1 := by rw [l.add,l.one,h,zero_add]
  have eq : 4*(a+c)*(7*b/2+c^2/(2*(a+c)))=2*c^2-7*(a+c)*(-2*b) := by field_simp;ring
  rcases test l h n u.nz k u r sys eq with ⟨X,p⟩|⟨v,p⟩
  · left
    refine ⟨X,?_⟩
    convert p using 1
    field_simp
    ring
  refine Or.inr ⟨?_,p⟩
  unfold witness at v
  linear_combination -v

end
end Three.LineForce
