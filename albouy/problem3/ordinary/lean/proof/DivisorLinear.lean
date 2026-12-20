import SpinChartFinal

/-! Two linear forms at the same prime can be compared by their derivatives. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}


abbrev ringAt (ι : k →+* K) (v : Fin 4 → K) (h : Prime p) :=
  Locus.atPrime (eval₂Hom ι v) h

def Low (ι : k →+* K) (v : Fin 4 → K) (x : K) : Prop :=
  ∃ a : MvPolynomial (Fin 4) k, a.totalDegree≤1 ∧ eval₂Hom ι v a=x

lemma col (ι : k →+* K) (v : Fin 4 → K) (i : Fin 4) : Low ι v (v i) :=
  ⟨X i,by rw [totalDegree_X],eval₂Hom_X' _ _ i⟩

lemma Low.linear (s : Low ι v x) (t : Low ι v y) {a b : K} (i : a∈ι.range)
    (j : b∈ι.range) : Low ι v (a*x+b*y) := by
  obtain ⟨m,r,rfl⟩ := s
  obtain ⟨n,w,rfl⟩ := t
  obtain ⟨a,rfl⟩ := i
  obtain ⟨b,rfl⟩ := j
  refine ⟨C a*m+C b*n,?_,by rw [map_add,map_mul,map_mul,eval₂Hom_C,eval₂Hom_C]⟩
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add];exact r)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add];exact w)

lemma high (h : Prime p) : 0<p.totalDegree := by
  by_contra! q
  have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero q)
  have n : p.coeff 0≠0 := fun z => h.ne_zero (by rw [e,z,map_zero])
  exact h.not_isUnit (by rw [e];exact (isUnit_iff_ne_zero.mpr n).map C)

lemma Low.form (s : Low ι v x) (t : Function.Injective (eval₂Hom ι v))
    (h : Prime p) (n : x≠0) (r : x⁻¹∉ringAt ι v h) :
    ∃ u : k, u≠0 ∧ x=eval₂Hom ι v p*ι u := by
  obtain ⟨a,l,rfl⟩ := s
  have w : p∣a := by by_contra z; exact r (Locus.inverse t h z)
  obtain ⟨b,rfl⟩ := w
  have q : b≠0 := by intro e; rw [e,mul_zero,map_zero] at n; exact n rfl
  rw [totalDegree_mul_of_isDomain h.ne_zero q] at l
  have d := high h
  have e := totalDegree_eq_zero_iff_eq_C.mp (show b.totalDegree=0 by omega)
  exact ⟨b.coeff 0,fun k => q (by rw [e,k,map_zero]),by rw [map_mul,←eval₂Hom_C ι v (b.coeff 0),←e]⟩

end
end Three.Divisor
