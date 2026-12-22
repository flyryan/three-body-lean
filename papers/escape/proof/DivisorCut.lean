import DivisorLinear

/-! A direction fixing one linear form can exclude another from the same divisor. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}


lemma Low.cut (s : Low ι v x) (m : Low ι v y)
    (t : Function.Injective (eval₂Hom ι v)) (h : Prime p)
    (n : x≠0) (r : x⁻¹∉ringAt ι v h) (d : Law D) (b : ∀ z∈ι.range, D z=0)
    (k : D x=0) (g : D y≠0) : y⁻¹∈ringAt ι v h := by
  have l : y≠0 := fun e => g (e ▸ d.zero)
  by_contra u
  obtain ⟨a,j,e⟩ := s.form t h n r
  obtain ⟨c,_,q⟩ := m.form t h l u
  rw [e,prodD d,b _ ⟨a,rfl⟩,mul_zero,add_zero] at k
  have z := (mul_eq_zero.mp k).resolve_right ((map_ne_zero_iff _ ι.injective).mpr j)
  exact g (by rw [q,prodD d,z,b _ ⟨c,rfl⟩,zero_mul,mul_zero,zero_add])

lemma Low.mem (s : Low ι v x) (h : Prime p) : x∈ringAt ι v h := by
  obtain ⟨a,_,rfl⟩ := s
  exact Locus.image _ _ a

lemma value (ι : k →+* K) (v : Fin 4 → K) (h : Prime p) (s : x∈ι.range) :
    x∈ringAt ι v h := by
  obtain ⟨a,rfl⟩ := s
  rw [←eval₂Hom_C ι v a]
  exact Locus.image _ _ _

end
end Three.Divisor
