import HorizonLeading

/-! A ring of coefficients independent of the distinguished coordinate. -/
namespace Three.Horizon
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable {H : Subring K} {a b : K} {m n : ℕ}


def reset (v : Fin 4 → K) (i : Fin 4) := if i=0 then 0 else v i

def without (ι : k →+* K) (v : Fin 4 → K) : Subring K :=
  ((eval₂Hom ι v).eqLocus (eval₂Hom ι (reset v))).map (eval₂Hom ι v)

abbrev first (ι : k →+* K) (v : Fin 4 → K) :=
  ringAt ι v (prime_X (i:=(0:Fin 4)))

lemma constants (ι : k →+* K) (v : Fin 4 → K) : ι.range≤without ι v := by
  rintro _ ⟨c,rfl⟩
  exact ⟨C c,(eval₂Hom_C _ _ _).trans (eval₂Hom_C _ _ _).symm,eval₂Hom_C _ _ _⟩

lemma ratio (ι : k →+* K) {i : Fin 4} (l : i≠0) : v i∈without ι v := by
  refine ⟨X i,?_,eval₂Hom_X' _ _ _⟩
  change eval₂Hom ι v (X i)=eval₂Hom ι (reset v) (X i)
  rw [eval₂Hom_X',eval₂Hom_X',reset,ite_eq_right l]

lemma without_le (ι : k →+* K) (v : Fin 4 → K) : without ι v≤first ι v := by
  rintro _ ⟨a,_,rfl⟩
  exact Locus.image _ _ _

lemma without_inv (n : Function.Injective (eval₂Hom ι v))
    (x : K) (m : x∈without ι v) : x⁻¹∈first ι v := by
  by_cases z : x=0
  · rw [z,inv_zero];exact Subring.zero_mem _
  obtain ⟨a,k,rfl⟩ := m
  apply Locus.inverse n
  rintro ⟨b,rfl⟩
  apply z
  rw [(show eval₂Hom ι v _=eval₂Hom ι (reset v) _ from k),map_mul,
    eval₂Hom_X',reset,ite_eq_left rfl,zero_mul]

end
end Three.Horizon
