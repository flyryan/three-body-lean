import Raw

/-! Formal differentiation in the position layer lowers position degree. -/
namespace Three
noncomputable section
open MvPolynomial
section Multivariate
variable {R : Type*} [CommRing R] {ι : Type*}

def wt (d : ι →₀ ℕ) := d.sum fun _ n => n

lemma wt_step (m : ι →₀ ℕ) (i : ι) :
    wt (m+Finsupp.single i 1)=wt m+1 := by
  rw [wt,wt,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [Finsupp.sum_single_index rfl]

lemma deg_pderiv (i : ι) (p : MvPolynomial ι R) :
    (pderiv i p).totalDegree ≤ p.totalDegree-1 := by
  apply Finset.sup_le
  intro m hm
  have h := mem_support_iff.mp hm
  rw [coeff_pderiv] at h
  have hp : m+Finsupp.single i 1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul h)
  have e : wt (m+Finsupp.single i 1) ≤ p.totalDegree := le_totalDegree hp
  rw [wt_step] at e
  change wt m ≤ _
  omega

variable [Fintype ι]

def derivVec (v : ι → MvPolynomial ι R) (p : MvPolynomial ι R) :=
  ∑ i, v i*pderiv i p

lemma deriv_law (v : ι → MvPolynomial ι R) : Law (derivVec v) := by
  constructor
  · intro p q
    simp only [derivVec,map_add,mul_add,Finset.sum_add_distrib]
  · intro p q
    simp only [derivVec,RingHom.id_apply,pderiv_mul,mul_add,Finset.sum_add_distrib,
      Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

@[simp] lemma derivVec_C (v : ι → MvPolynomial ι R) (c : R) :
    derivVec v (C c)=0 := by simp [derivVec]
@[simp] lemma derivVec_X (v : ι → MvPolynomial ι R) (i : ι) : derivVec v (X i)=v i := by
  classical
  unfold derivVec
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    rw [pderiv_X_of_ne (Ne.symm ne),mul_zero]
  · simp

lemma degree_derivVec {v : ι → MvPolynomial ι R} {n : ℕ}
    (d : ∀ i, (v i).totalDegree ≤ n) (p : MvPolynomial ι R) :
    (derivVec v p).totalDegree ≤ n+(p.totalDegree-1) := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (d i) (deg_pderiv i p))

lemma drop_degree {v : ι → MvPolynomial ι R} (d : ∀ i, (v i).totalDegree ≤ 0)
    {p : MvPolynomial ι R} (nz : derivVec v p≠0) :
    (derivVec v p).totalDegree < p.totalDegree := by
  have n : p.totalDegree≠0 := by
    intro z
    rw [totalDegree_eq_zero_iff_eq_C.mp z,derivVec_C] at nz
    exact nz rfl
  have le := degree_derivVec d p
  omega
end Multivariate

variable {K R : Type*} [Field K] [Field R] {P : Cover K}

def stream (p : Raw R) : Raw R := derivVec (fun i => C (X i)) p

lemma stream_drop {p : Raw R} (h : stream p≠0) : (stream p).totalDegree < p.totalDegree :=
  drop_degree (fun _ => (totalDegree_C _).le) h

lemma lift_der (H : Chart R K P) {D : Poly K → Poly K}
    (d : Free D P.x P.y) (dc : ∀ t ∈ P.base, D (C t)=0) (p : Raw R) :
    D (H.lift p)=H.lift (stream p) := by
  have law : Law (stream (R:=R)) := deriv_law _
  induction p using MvPolynomial.induction_on with
  | C r => rw [H.lift_C,H.constant_map d dc]; simp [stream]
  | add p q hp hq => rw [map_add,d.rule.add,hp,hq,law.add,map_add]
  | mul_X p i hp =>
    rw [map_mul,prodD d.rule,hp,prodD law,map_add,map_mul,map_mul,H.lift_X,Chart.step d]
    simp [stream]

lemma lift_constant (H : Chart R K P) {p : Raw R} {k : K}
    (n : k≠0) (d : p.totalDegree=0) (e : H.lift p=C k) : IsUnit p := by
  have eq := totalDegree_eq_zero_iff_eq_C.mp d
  rw [eq,H.lift_C] at e
  let c := (p.coeff 0).coeff 0
  have ce : H.e c=k := by
    have q := congrArg (fun x : Poly K => x.coeff 0) e
    simpa [coeff_map,coeff_C,c] using q
  have m : p.coeff 0=C c := MvPolynomial.map_injective H.e H.e.injective
    (by rw [map_C,ce,e])
  have nc : c≠0 := fun h => n (by rw [←ce,h,map_zero])
  rw [eq,m]
  exact ((isUnit_iff_ne_zero.mpr nc).map (C : R →+* Poly R)).map C

#print axioms lift_der
end
end Three
