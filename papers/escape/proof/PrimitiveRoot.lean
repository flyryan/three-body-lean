import PrimitiveSigns

/-! The equation for the product of a distance with an antiderivative. -/
namespace Three.Primitive
noncomputable section
open ZPlane ZPlane.Body Charted Divisor Parity Polynomial
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D : K → K} {F : K[X] → K[X]}
    {G H : K[X]} {x y z u : K} {i j : Fin 3} {σ : Fin 3 → K →+* K}


def rate (P : Body K) (D : K → K) (i : Fin 3) := D (P.q i)/(2*P.q i)

lemma rise (l : Law D) (v : P.ρ i≠0) : D (P.ρ i)=rate P D i*P.ρ i := by
  rw [rate,q,prodD l]
  field_simp
  ring

lemma cartesian (l : Law D) (v : P.ρ i≠0) (a : D y=part σ i x) :
    D (P.ρ i*y)=Parity.component P σ i x+rate P D i*(P.ρ i*y) := by
  rw [prodD l,rise l v,a,Parity.component]
  ring

omit [CharZero K] in
lemma regular (M : P.Model ι.range) (l : P.Ray z D) (b : ∀ v∈ι.range, D v=0)
    (w : z∈ι.range) (h : Prime p) (n : (P.q i)⁻¹∈ringAt ι P.cols h) :
    rate P D i∈ringAt ι P.cols h := by
  have c : P.q i∈(P.table ι).range := by
    obtain ⟨a,_,e⟩ := xi M i
    obtain ⟨g,_,f⟩ := eta M i
    rw [M.sq]
    exact Subring.mul_mem _ ⟨a,e⟩ ⟨g,f⟩
  obtain ⟨a,t⟩ := Transverse.preserves l b w _ c
  have u := value ι P.cols h (old_inv (x:=2) ⟨2,map_ofNat ι 2⟩)
  rw [rate,div_eq_mul_inv,mul_inv,←t]
  exact Subring.mul_mem _ (Locus.image _ _ a) (Subring.mul_mem _ u n)

end
end Three.Primitive
