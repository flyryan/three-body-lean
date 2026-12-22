import LineAverageFinal

/-! Change the independent gap from x to y and the shape coordinate from s to its reciprocal. -/
namespace Three.LineBranch
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x A B : E} {i : K →+* E} {a b c : K}


def reverseD (D : E → E) (s y : E) := -(s^2)*D y

omit [CharZero E] in
theorem reverse_law (l : Law D) (s : E) : Law (reverseD D s) := logD_law l _

omit [CharZero E] in
theorem reverse_step (l : Law D) (k : D s=1) (n : s≠0) :
    reverseD D s s⁻¹ = 1 := by
  rw [reverseD,LineResidue.inv l n,k];field_simp

omit [CharZero E] in
theorem reverse_force (a b c : E) (n : s≠0) (o : 1+s≠0) :
    LineBalance.first c b a s⁻¹=s^2*(turn a b c s+s*LineBalance.first a b c s) ∧
    turn c b a s⁻¹= -s*turn a b c s := by
  unfold turn LineBalance.first LineBalance.second Δ
  rw [show 1+s⁻¹=(1+s)/s by field_simp;ring]
  constructor <;> field_simp <;> ring

omit [CharZero E] in
theorem reverse_system (l : Law D) (k : D s=1) (n : s≠0) (o : 1+s≠0)
    {a b c : E}
    (t : LineValue.System D x A B (LineBalance.first a b c s) (turn a b c s)) :
    LineValue.System (reverseD D s) (s*x) (-B-s*A) (B/s)
      (LineBalance.first c b a s⁻¹) (turn c b a s⁻¹) := by
  have r : ratio (reverseD D s) (s*x) = -s-s^2*ratio D x := by
    rw [ratio,reverseD,prodD l,k,ratio]
    field_simp [t.gap]
    ring
  obtain ⟨f,g⟩ := reverse_force a b c n o
  refine ⟨mul_ne_zero n t.gap,?_,?_,?_⟩
  · rw [r,t.factor]; field_simp
  · rw [r,g,f,reverseD,l.sub,l.neg,prodD l,k,t.second,t.first]
    ring
  rw [g,reverseD,div_eq_mul_inv,prodD l,LineResidue.inv l n,k,t.second]
  field_simp
  ring

end
end Three.LineBranch
