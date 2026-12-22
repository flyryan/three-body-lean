import LineForceTriplet

/-! The hierarchical branch is impossible at a collision of adjacent bodies. -/
namespace Three.LineForce
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {s z A B x : E} {a b c : K}


theorem adjacent (l : Law D) (h : D s=1) (u : Data P (logD D s) s)
    (sys : LineValue.System D x A B (LineBalance.first (P.i a) (P.i b) (P.i c) s)
      (turn (P.i a) (P.i b) (P.i c) s))
    (d : b+c≠0) (k : 14*a+5*(b+c)≠0) :
    ∃ X : K, Reading P (logD D s) s (s*B) (2*(b+c)) X (c*(X-2*c)/(b+c)) := by
  obtain ⟨_,_,r⟩ := near u.vanish u.nz a d
  have m : 1+s ≠ 0 := (P.one.add u.vanish).ne (by simp)
  have eq : 4*(b+c)*(c^2/(2*(b+c)))=2*(-c)^2-7*(b+c)*0 := by field_simp;ring
  rcases test l h u.nz m h u r sys eq with ⟨X,p⟩|⟨v,_⟩
  · refine ⟨X,?_⟩
    convert p using 1
    ring
  unfold witness at v
  exfalso
  apply mul_ne_zero d k
  linear_combination -v

end
end Three.LineForce
