import BoundaryLiftTerms

/-! The same exponent and polynomial work for every center, scale and parameter specialization. -/
namespace Three.BoundaryLift
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint 
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


def bias (d : ℕ) (L c t : ℝ) := L^(2*d) * ((t-c)^2)^d

lemma factor (d : ℕ) (L c t : ℝ) :
    (L*(t-c))^(2*d)=bias d L c t := by
  rw [bias,mul_pow,pow_mul (t-c)]

theorem choose_min [Nontrivial R] (f z : MvPolynomial ι R) :
    ∃ d : ℕ, 0<d ∧ ∃ q : Polynomial (Polynomial (Polynomial R)), q≠0 ∧
      ∀ (φ : R →+* ℝ) (c L : ℝ), (∃ x,eval₂Hom φ x f=0) →
      ∃ x, eval₂Hom φ x f=0 ∧ read (read (read φ c) L) (eval₂Hom φ x z) q=0 ∧
        ∀ u,eval₂Hom φ u f=0 →
          bias d L c (eval₂Hom φ x z) ≤ weight d u+bias d L c (eval₂Hom φ u z) := by
  obtain ⟨d,hd,q,hq,a⟩:=BoundaryCost.select_min (equation f z) (lift z)
  refine ⟨d,hd,q,hq,?_⟩
  rintro φ c L ⟨v,h⟩
  let ext := fun x=>augment x (L*(eval₂Hom φ x z-c))
  have j : ∀ x,eval₂Hom φ x f=0 →
      eval₂Hom (read (read φ c) L) (ext x) (equation f z)=0 :=
    fun _ k=>(zero φ c L _ f z).mpr ⟨k,rfl⟩
  obtain ⟨y,b,e,k⟩:=a _ ⟨_,j _ h⟩
  obtain ⟨r,t⟩:=(zero φ c L y f z).mp b
  rw [lifted] at e
  refine ⟨restrict y,r,e,fun u w=>?_⟩
  have g:=k _ (j _ w)
  rw [cost_split,cost_split,t,factor] at g
  change _≤(L*(eval₂Hom φ u z-c))^(2*d)+weight d u at g
  rw [factor,add_comm _ (weight d u)] at g
  exact (le_add_of_nonneg_right (SamplePoint.nonneg _ _)).trans g

end
end Three.BoundaryLift
