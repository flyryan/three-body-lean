import ProjectiveSample

/-! The radial correction in the chain rule is exactly the Euler derivative. -/
namespace Three.Projective
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial


lemma chain {ψ : R →+* E} {T : R → R} {k : E}
    (l : Law D) (u : ∀ x : ℝ, D (ψ (C x))=0) (b : Law T)
    (d : ∀ x, T (C x)=0) (z : ∀ i, D (ψ (X i))=ψ (T (X i))-k*ψ (X i)) (p : R) :
    D (ψ p)=ψ (T p)-k*ψ (derivVec X p) := by
  have t := deriv_law (X : Idx → R)
  induction p using MvPolynomial.induction_on with
  | C x => rw [derivVec_C,d,map_zero,mul_zero,sub_zero,u]
  | add p q e f =>
    rw [map_add,l.add,b.add,t.add,map_add,map_add,e,f]
    ring
  | mul_X p i e =>
    rw [map_mul,prodD l,e,z,prodD b,prodD t,derivVec_X,map_add,map_add,map_mul,
      map_mul,map_mul,map_mul]
    ring

lemma move {k : E} {a b : ℝ} (l : Delta (φ.comp sc) D)
    (t : ℝ) (u v w : Phase) (e : D (φ u)=φ (sc a)*φ v+φ (sc b)*φ w-k*φ u) :
    D (φ (sc t)*φ u)=φ (sc a)*(φ (sc t)*φ v)+
      φ (sc b)*(φ (sc t)*φ w)-k*(φ (sc t)*φ u) := by
  rw [prodD l.law,show D (φ (sc t))=0 from l.fixed t,e]
  ring

end
end Three.Projective
