import Coordinates
/-! A polynomial derivation with arbitrary prescribed polynomial
values on the Cartesian generators. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type*} [Field K] {P : Cover K} {D : Poly K → Poly K}
    {q v : Idx → Poly K}

def along (D : Poly K → Poly K) (q v : Idx → Poly K) (p : Poly K) :=
  bracket (derivVec q) D p + derivVec (fun i => D (q i) + v i) p

lemma along_law (d : Law D) (q v : Idx → Poly K) : Law (along D q v) :=
  (law_bracket (deriv_law q) d).plus (deriv_law _)

lemma along_base (d : Law D) (q v : Idx → Poly K) {x} (h : D (C x)=0) :
    along D q v (C x)=0 := by
  simp only [along,bracket,h,derivVec_C,d.zero,(deriv_law q).zero,sub_zero,add_zero]

lemma along_q (d : Free D P.x P.y) (q v : Idx → Poly K) (i) :
    along D q v (P.pos i)=q i := by
  rw [along,bracket,d.pos,derivVec_X,Cover.pos,derivVec_C,derivVec_C,d.rule.zero,
    sub_zero,add_zero]

lemma along_v (dv : ∀ i, D (X i)=0) (q v : Idx → Poly K) (i) :
    along D q v (X i)=v i := by
  rw [along,bracket,dv,(deriv_law q).zero,derivVec_X,derivVec_X]
  ring

lemma uniform_deg (q : Idx → Poly K) : ∃ n, ∀ i, (q i).totalDegree ≤ n := by
  exact ⟨Finset.univ.sup (fun i => (q i).totalDegree),
    fun i => Finset.le_sup (f:=fun i => (q i).totalDegree) (Finset.mem_univ i)⟩

lemma along_bound [CharZero K] (d : Free D P.x P.y)
    (dc : ∀ a∈P.base, D (C a)=0) (q v : Idx → Poly K) :
    ∃ n, ∀ p, (along D q v p).totalDegree ≤ p.totalDegree+n := by
  obtain ⟨m,hm⟩ := uniform_deg q
  obtain ⟨k,hk⟩ := uniform_deg (fun i => D (q i)+v i)
  refine ⟨m+k+1,?_⟩
  intro p
  have deg := free_deg d.rule d.vel (free_coeff d dc)
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (degree_derivVec hm _).trans (by have := deg p;omega)
    · exact (deg _).trans (by have := degree_derivVec hm p;omega)
  · exact (degree_derivVec hk p).trans (by omega)

#print axioms along_bound
end
end Three
