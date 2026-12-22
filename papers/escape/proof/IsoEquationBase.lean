import IsoMeanFinal

/-! A polynomial differential equation obtained by multiplication by the sixth power of the shape variable. -/
namespace Three.IsoEquation
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame IsoIndicial IsoTaylor IsoEnds LineBranch LineAverage LinePolynomial LineChart
variable {K E : Type*} [Field K] [Field E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {R b : E} {e : K}
  {F : Fin (n+1) → E} {i : K →+* E} {j : FieldOf K →+* E}


def polynomial (e R b c d : E) :=
  b*(R^4*(R^2-1)*d+R^3*c) - R^2*(R^2-1)*(R^3-8)*c
    -(3*R^6+(e+32)*R^3-48*R)*b + 2*(R^2-1)*(R^3-8)^2

def Sol (D : E → E) (R b e : E) : Prop := polynomial e R b (D b) (D (D b))=0

lemma forward (l : Law D) (g : D R=1) (b : E) :
    logD D R (R*b) = R*b+R^2*D b ∧
    logD D R (logD D R (R*b)) = R*b+3*R^2*D b+R^3*D (D b) := by
  unfold logD
  simp only [prodD l,g,l.add,one_mul]
  constructor <;> ring

lemma backward (l : Law D) (g : D R=1) (n : R≠0) (b : E) :
    logD (reverseD D R) R⁻¹ (R⁻¹^2*b) = 2*R⁻¹^2*b-R⁻¹*D b ∧
    logD (reverseD D R) R⁻¹ (logD (reverseD D R) R⁻¹ (R⁻¹^2*b)) =
      4*R⁻¹^2*b-3*R⁻¹*D b + D (D b) := by
  have a : ∀ x, logD (reverseD D R) R⁻¹ x= -R*D x := by
    intro x
    unfold logD reverseD
    field_simp
  have f : logD (reverseD D R) R⁻¹ (R⁻¹^2*b) = 2*R⁻¹^2*b-R⁻¹*D b := by
    rw [a,prodD l,powerD l,LineResidue.inv l n,g]
    field_simp
    ring
  refine ⟨f,?_⟩
  rw [f,a,l.sub,prodD l,prodD l,prodD l,powerD l,LineResidue.inv l n,g,LineWall.digit l]
  field_simp
  ring

end
end Three.IsoEquation
