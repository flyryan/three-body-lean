import Weight

/-!
# Reversibility of a position-dependent acceleration

The acceleration can be arbitrary in the position field. For every
nonzero polynomial whose vanishing is preserved there is a nonzero
polynomial first integral divisible by it.
-/
namespace Three
noncomputable section
open MvPolynomial
variable {K R : Type*} [Field K] [Field R]
variable {D : Poly K → Poly K} {P : Cover K}

def motion (D : Poly K → Poly K) (A : Idx → K) (p : Poly K) := D p+force A p

lemma motion_law (d : Law D) (A : Idx → K) : Law (motion D A) := by
  constructor
  · intro f g
    unfold motion
    rw [d.add,(force_law A).add]
    ring
  · intro f g
    simp only [motion,prodD d,prodD (force_law A),RingHom.id_apply]
    ring

lemma motion_C (A : Idx → K) (a : K) : motion D A (C a)=D (C a) := by
  rw [motion,force_C,add_zero]

lemma motion_X (dv : ∀ i, D (X i)=0) (A : Idx → K) (i : Idx) :
    motion D A (X i)=C (A i) := by rw [motion,dv,force_X,zero_add]

def flipV : Poly K →+* Poly K := eval₂Hom C (fun i => -X i)
lemma flip_C (c : K) : flipV (C c)=C c := eval₂Hom_C _ _ _
lemma flip_X (i : Idx) : flipV (X i : Poly K)= -X i := eval₂Hom_X' _ _ _

lemma flip_flip (p : Poly K) : flipV (flipV p)=p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [flip_C,flip_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,flip_X,map_neg,flip_X,neg_neg]

lemma flip_linear {p : Poly K} (hp : Hom 1 p) : flipV p= -p := by
  rw [p.as_sum,map_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have e : m.degree=1 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hm)
  obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff m).mp e
  rw [monomial_eq,Finsupp.prod_single_index (by rw [pow_zero]),pow_one,
    map_mul,flip_C,flip_X,mul_neg]

lemma motion_reverse (d : Law D) (dv : ∀ i, D (X i)=0)
    (dc : ∀ k : K, Hom 1 (D (C k))) (A : Idx → K) (p : Poly K) :
    motion D A (flipV p) = -flipV (motion D A p) := by
  have l := motion_law d A
  induction p using MvPolynomial.induction_on with
  | C a => rw [flip_C,motion_C,flip_linear (dc a),neg_neg]
  | add p q hp hq => rw [map_add,l.add,hp,hq,l.add,map_add,neg_add]
  | mul_X p i hp =>
    rw [map_mul,prodD l,prodD l,hp,flip_X,l.neg,motion_X dv,map_add,map_mul,map_mul,
      flip_X,flip_C]
    ring

lemma cofactor_bound {A : Idx → K} (d : Law D) (dv : ∀ i, D (X i)=0)
    (hc : ∀ k : K, Hom 1 (D (C k))) {f a : Poly K} (nf : f≠0)
    (h : motion D A f=a*f) : a.totalDegree ≤ 1 := by
  by_cases na : a=0
  · simp [na]
  have le : (motion D A f).totalDegree ≤ f.totalDegree+1 :=
    (totalDegree_add _ _).trans (max_le (free_deg d dv hc f)
      ((force_degree A f).trans (by omega)))
  rw [h,totalDegree_mul_of_isDomain na nf] at le
  omega

lemma linear_part {A : Idx → K} (d : Law D) (dv : ∀ i, D (X i)=0)
    (hc : ∀ k : K, Hom 1 (D (C k))) {f a : Poly K} (nf : f≠0)
    (h : motion D A f=a*f) :
    D (HC f.totalDegree f) = HC 1 a * HC f.totalDegree f := by
  have le := cofactor_bound d dv hc nf h
  have eq := congrArg (HC (f.totalDegree+1)) h
  rw [linear_split le,add_mul] at eq
  have mk : HC (f.totalDegree+1) (HC 1 a*f) = HC 1 a*HC f.totalDegree f :=
    hom_inc (D:=fun g => HC 1 a*g) (fun _ _ => mul_add ..) (mul_zero _)
      (fun n p hp => by rw [add_comm n]; exact (homhc 1 a).mul hp) f f.totalDegree
  have z : HC (f.totalDegree+1) (force A f)=0 :=
    hc_zero _ ((force_degree A f).trans_lt (by omega))
  have z' : HC (f.totalDegree+1) f=0 := hc_zero _ (by omega)
  have rr := free_hc d dv hc f f.totalDegree
  unfold HC at *
  rw [motion,map_add,rr,z,add_zero,map_add,homogeneousComponent_C_mul,z',mul_zero,
    zero_add,mk] at eq
  exact eq

lemma conservation {A : Idx → K} (d : Law D) (dv : ∀ i, D (X i)=0)
    (hc : ∀ k : K, Hom 1 (D (C k))) {f : Poly K} (nf : f≠0)
    {b : K} (h : motion D A f=C b*f) :
    f*flipV f≠0 ∧ motion D A (f*flipV f)=0 := by
  constructor
  · refine mul_ne_zero nf ?_
    intro e
    exact nf (by rw [←flip_flip f,e,map_zero])
  · rw [prodD (motion_law d A),motion_reverse d dv hc,h,map_mul,flip_C]
    ring

theorem integral_multiple [CharZero K] [Infinite R] (H : Chart R K P)
    (d : Free D P.x P.y) (dc : ∀ t∈P.base, D (C t)=0)
    (A : Idx → K) {f : Poly K} (nf : f≠0) (stable : f ∣ motion D A f) :
    ∃ g : Poly K, f∣g ∧ g≠0 ∧ motion D A g=0 := by
  obtain ⟨a,e⟩ := stable
  rw [mul_comm] at e
  have hc := free_coeff d dc
  have le := cofactor_bound d.rule d.vel hc nf e
  have linear := linear_part d.rule d.vel hc nf e
  obtain ⟨b,nb,scale⟩ := remove_linear H d dc (top_nz nf) linear
  have n : C b*f ≠ 0 := mul_ne_zero (C_ne_zero.mpr nb) nf
  have eq : motion D A (C b*f) = C (a.coeff 0)*(C b*f) := by
    rw [prodD (motion_law d.rule A),motion_C,scale,e]
    linear_combination C b*f*(linear_split le)
  exact ⟨_,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    conservation d.rule d.vel hc n eq⟩

theorem principal_intersects_constants [CharZero K] [Infinite R] (H : Chart R K P)
    (d : Free D P.x P.y) (dc : ∀ t∈P.base, D (C t)=0)
    (A : Idx → K) (I : Ideal (Poly K))
    (principal : ∃ f : Poly K, f≠0 ∧ I=Ideal.span {f})
    (stable : ∀ f ∈ I, motion D A f ∈ I) :
    ∃ g ∈ I, g≠0 ∧ motion D A g=0 := by
  obtain ⟨f,nf,rfl⟩ := principal
  have e := stable f (Ideal.mem_span_singleton.mpr (dvd_refl _))
  obtain ⟨g,div,ng,mg⟩ := integral_multiple H d dc A nf (Ideal.mem_span_singleton.mp e)
  exact ⟨g,Ideal.mem_span_singleton.mpr div,ng,mg⟩

#print axioms integral_multiple
#print axioms principal_intersects_constants
end
end Three
