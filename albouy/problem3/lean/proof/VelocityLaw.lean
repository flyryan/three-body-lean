import VelocityDegree

/-! A chosen polynomial velocity derivative is determined by its
values on the six coordinates and on the constant field. -/
namespace Three.ZPlane
noncomputable section
open MvPolynomial
variable {K E : Type*} [Field K] [CommRing E]

namespace UV
variable {D : K → K}

def onCoeff (d : Law D) (p : UV K) : UV K :=
  AddMonoidAlgebra.map (show K →+ K from ⟨⟨D,d.zero⟩,d.add⟩) p

lemma onCoeff_at (d : Law D) (p : UV K) (n) :
    (onCoeff d p).coeff n=D (p.coeff n) := rfl

lemma onCoeff_law (d : Law D) : Law (onCoeff d) := by
  constructor
  · intro p q;apply MvPolynomial.ext;intro i;simp [onCoeff_at,d.add]
  · intro p q
    apply MvPolynomial.ext
    intro i
    have m {α : Type} (s : Finset α) (f : α → K) : D (∑ i∈s, f i)=∑ i∈s, D (f i) :=
      map_sum (show K →+ K from ⟨⟨D,d.zero⟩,d.add⟩) f s
    simp [onCoeff_at,coeff_mul,m,prodD d,Finset.sum_add_distrib]

lemma onCoeff_c (d : Law D) (a) : onCoeff d (c a)=c (D a) := by
  apply MvPolynomial.ext;intro i
  rw [onCoeff_at,c,coeff_C,coeff_C]
  split <;> simp [d.zero]

lemma onCoeff_X (d : Law D) (j) : onCoeff d (X j)=0 := by
  apply MvPolynomial.ext;intro i
  rw [onCoeff_at,coeff_X]
  split <;> simp [d.one,d.zero]

lemma variable_law (i : Fin 2) : Law (fun p : UV K => pderiv i p) := by
  constructor <;> intro p q
  · rw [map_add]
  · simp only [pderiv_mul,RingHom.id_apply]

end UV

namespace Body
open UV
variable {P : Body K} {S : Subring K}

lemma Model.uvExt [CharZero K] {φ : UV K →+* E} {D L : UV K → E}
    (M : P.Model S) (d : Rule φ D) (e : Rule φ L)
    (sub : ∀ a∈S, D (c a)=L (c a)) (x : D (c P.x)=L (c P.x))
    (r : D (c P.r)=L (c P.r)) (y : D (c P.y)=L (c P.y))
    (b : D (c P.d)=L (c P.d)) (u : D U=L U) (v : D UV.V=L UV.V) : D=L := by
  have h := M.unique (d.pre c) (e.pre c) sub x r y b
  have f (a) : D (c a)=L (c a) := congrFun h a
  have g (i : Fin 2) : D (X i)=L (X i) := by fin_cases i; exact u;exact v
  funext p
  induction p using MvPolynomial.induction_on with
  | C a => exact f a
  | add p q h k => rw [d.add,e.add,h,k]
  | mul_X p i h => rw [d.mul,e.mul,h,g]

lemma Model.motion (M : P.Model S) (x r y b u v : UV K) :
    ∃ D, Law D ∧ (∀ a∈S, D (c a)=0) ∧ D (c P.x)=x ∧ D (c P.r)=r ∧
      D (c P.y)=y ∧ D (c P.d)=b ∧ D U=u ∧ D UV.V=v := by
  obtain ⟨_,d1,b1,x1,r1,y1,s1⟩ := M.free 1 0 0 0
  obtain ⟨_,d2,b2,x2,r2,y2,s2⟩ := M.free 0 1 0 0
  obtain ⟨_,d3,b3,x3,r3,y3,s3⟩ := M.free 0 0 1 0
  obtain ⟨_,d4,b4,x4,r4,y4,s4⟩ := M.free 0 0 0 1
  refine ⟨_,((((((onCoeff_law d1).scale x).plus ((onCoeff_law d2).scale r)).plus
    ((onCoeff_law d3).scale y)).plus ((onCoeff_law d4).scale b)).plus
    ((variable_law 0).scale u)).plus ((variable_law 1).scale v),?_,?_,?_,?_,?_,?_,?_⟩
  · intro a m;simp [onCoeff_c,b1 a m,b2 a m,b3 a m,b4 a m]
  · simp [onCoeff_c,x1,x2,x3,x4]
  · simp [onCoeff_c,r1,r2,r3,r4]
  · simp [onCoeff_c,y1,y2,y3,y4]
  · simp [onCoeff_c,s1,s2,s3,s4]
  · simp [U,onCoeff_X,pderiv_X_of_ne (show (0:Fin 2)≠1 by decide)]
  · simp [UV.V,onCoeff_X,pderiv_X_of_ne (show (1:Fin 2)≠0 by decide)]

end Body
end
end Three.ZPlane
