import LineResidueChain

/-! A primitive for the cubic and quadratic collision terms -/
namespace Three.LineResidue
noncomputable section
open ZPlane LinePole LineField LogPole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {D Z : E → E} {a u v r h p H P Q L n x y : E} {N : ℕ} {c : ℕ → E}


def correction (n a r v p h : E) : E :=
  (2:E)⁻¹*n*a^2*r^2*v^2+(2*a*r*p-n*a^2*r*h)*v

lemma correctionD (d : Law D) (i : D a = 0) (j : D r = 0) (l : D n = 0)
    (t : D v = -v^2) :
    D (correction n a r v p h) =
      -(n*a^2*r^2*v^3) - (2*a*r*p-n*a^2*r*h)*v^2 +
        r*(2*a*D p-n*a^2*D h)*v := by
  have g : D 2 = 0 := by rw [show (2:E) = 1+1 by norm_num,d.add,d.one];ring
  unfold correction
  simp only [d.add,d.sub,prodD d,sq,half d,g,i,j,l,t]
  ring

lemma eliminate (d : Law D) (g : Law Z) (aa : D a = 0) (ar : D r = 0)
    (an : D n = 0) (za : Z a = 0) (zr : Z r = 0) (zn : Z n = 0)
    (dv : D v = -v^2) (zv : Z v = a*v^2) (b : H = r*v+h)
    (f : P = n*a*r*v+p) (j : D P = L - n*Z H)
    (k : D Q = (L-(n-2)*Z H)*P-H*Z P) :
    D (Q - (2:E)⁻¹*P^2 + correction n a r v p h) =
      r*(2*a*L-Z p-n*a^2*D h)*v + (2*Z h*p-h*Z p) := by
  rw [d.add,energy d j k,expand g za zr zn zv b f,correctionD d aa ar an dv]
  rw [f,b,d.add,g.add,prodD d,prodD d,prodD d,prodD g,an,aa,ar,dv,zr,zv] at j
  linear_combination 2*r*a*v*j

end
end Three.LineResidue
