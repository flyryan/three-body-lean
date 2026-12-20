import Horizontal
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Localization of a height-one prime without dimension theory

Pick a nonzero element of least velocity degree. Clearing denominators
of both factors of a hypothetical factorization proves irreducibility
over K. Contraction of its principal prime then gives the original ideal
by minimality. All denominators being cancelled have been proved outside
the prime.
-/
namespace Three
noncomputable section
open MvPolynomial

variable {R K : Type*} [Field R] [Field K] {P : Cover K}
    {D : Poly K → Poly K} {B : Subring K} {I : Ideal (Poly B)}

def Clears (B : Subring K) : Prop :=
  ∀ f : Poly K, ∃ (c : B) (p : Poly B), c≠0 ∧ embed B p=C (c:K)*f
def Horizontal (I : Ideal (Poly B)) : Prop :=
  ∀ c : B, c≠0 → C c∉I

lemma clears_velocity [CharZero K] (H : Chart R K P) (h : Positions P B)
    (d : Free D P.x P.y) (dc : ∀ t∈P.base, D (C t)=0) : Clears B := by
  intro f
  have mem : f ∈ scaled (embed B).range := by
    apply coefficients_in
    · exact fun i => into_scaled _ (show (X i:Poly K) ∈ (embed B).range from
        ⟨X i,map_X _ _⟩)
    intro m
    obtain ⟨p,np,hp⟩ := H.clears h d dc (f.coeff m)
    exact ⟨H.atQ p,np,⟨C (⟨_,H.atQ_mem h p⟩ : B),map_C _ _⟩,
      ⟨C (⟨_,hp⟩ : B),by rw [←map_mul];exact map_C _ _⟩⟩
  obtain ⟨c,nc,⟨t,et⟩,p,e⟩ := mem
  have cc : (t.coeff 0:K)=c := by
    have eq := congrArg (fun a : Poly K => a.coeff 0) et
    simpa [embed,coeff_map,coeff_C] using eq
  exact ⟨t.coeff 0,p,fun z => nc (by rw [←cc,z];rfl),by rw [cc,e]⟩

lemma emb_nz {p : Poly B} (np : p≠0) : embed B p ≠ 0 :=
  (map_ne_zero_iff _ (embed_inj B)).mpr np

lemma ncoeff {b : B} (n : b≠0) : (C (b:K) : Poly K) ≠ 0 :=
  C_ne_zero.mpr (fun e => n (Subtype.ext e))

lemma embed_scale {c : B} {p : Poly B} {f : Poly K} (n : c≠0)
    (e : embed B p=C (c:K)*f) (nf : f≠0) :
    p≠0 ∧ (embed B p).totalDegree=f.totalDegree := by
  rw [e]
  constructor
  · intro z
    exact mul_ne_zero (ncoeff n) nf (by rw [←e,z,map_zero])
  · rw [totalDegree_mul_of_isDomain (ncoeff n) nf,totalDegree_C,zero_add]

lemma unit_degree {f : Poly K} (n : f≠0) (e : f.totalDegree=0) : IsUnit f := by
  rw [totalDegree_eq_zero_iff_eq_C.mp e] at n ⊢
  exact (isUnit_iff_ne_zero.mpr (C_ne_zero.mp n)).map C

lemma positive_degree (hor : Horizontal I) {p : Poly B} (hp : p∈I) (np : p≠0) :
    0 < (embed B p).totalDegree := by
  by_contra! bad
  have c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero bad)
  have e : p=C (p.coeff 0) := by
    apply embed_inj B
    simpa only [embed,coeff_map,map_C] using c
  have n : p.coeff 0 ≠ 0 := fun z => np (by rw [e,z,map_zero])
  exact hor _ n (e ▸ hp)

lemma minimum_prime (clear : Clears B) (hor : Horizontal I) (div : Divisor I) :
    ∃ f ∈ I, Prime (embed B f) := by
  classical
  let S (n : ℕ) := ∃ f ∈ I, f≠0 ∧ (embed B f).totalDegree=n
  have some : ∃ n, S n := by
    obtain ⟨f,hf,nf⟩ := div.nz
    exact ⟨_,f,hf,nf,rfl⟩
  obtain ⟨f,hf,nf,df⟩ := Nat.find_spec some
  refine ⟨f,hf,UniqueFactorizationMonoid.irreducible_iff_prime.mp ⟨?_,?_⟩⟩
  · intro u
    exact (positive_degree hor hf nf).ne'
      (isUnit_iff_totalDegree_of_isReduced.mp u).2
  intro p q eq
  have np : p≠0 := left_ne_zero_of_mul (eq.symm.trans_ne (emb_nz nf))
  have nq : q≠0 := right_ne_zero_of_mul (eq.symm.trans_ne (emb_nz nf))
  obtain ⟨a,r,na,er⟩ := clear p
  obtain ⟨b,s,nb,es⟩ := clear q
  have e : r*s=C (a*b)*f := by
    apply embed_inj B
    rw [map_mul,map_mul,map_mul,map_mul,er,es,eq,
      show embed B (C a)=C (a:K) from map_C _ _,show embed B (C b)=C (b:K) from map_C _ _]
    ring
  have prod : r*s∈I := e.symm ▸ I.mul_mem_left (C (a*b)) hf
  rw [eq,totalDegree_mul_of_isDomain np nq] at df
  rcases div.prime.mem_or_mem prod with h|h
  · obtain ⟨n,g⟩ := embed_scale na er np
    have le := Nat.find_min' some (show S p.totalDegree from ⟨r,h,n,g⟩)
    exact Or.inr (unit_degree nq (by omega))
  · obtain ⟨n,g⟩ := embed_scale nb es nq
    have le := Nat.find_min' some (show S q.totalDegree from ⟨s,h,n,g⟩)
    exact Or.inl (unit_degree np (by omega))

lemma localized_equation (clear : Clears B) (hor : Horizontal I) (div : Divisor I) :
    ∃ f ∈ I, Prime (embed B f) ∧ ∀ g, g∈I ↔ embed B f ∣ embed B g := by
  obtain ⟨f,hf,p⟩ := minimum_prime clear hor div
  let L : Ideal (Poly K) := Ideal.span {embed B f}
  let : L.IsPrime := (Ideal.span_singleton_prime p.ne_zero).mpr p
  let J := L.comap (embed B)
  have iff (g) : g∈J ↔ embed B f ∣ embed B g := Ideal.mem_span_singleton
  have le : J ≤ I := by
    intro g hg
    obtain ⟨q,eq⟩ := (iff _).mp hg
    obtain ⟨b,r,nb,er⟩ := clear q
    have e : C b*g=f*r := by
      apply embed_inj B
      rw [map_mul,map_mul,eq,er,show embed B (C b)=C (b:K) from map_C _ _]
      ring
    have m : C b*g ∈ I := by rw [e];exact I.mul_mem_right _ hf
    exact (div.prime.mem_or_mem m).resolve_left (hor b nb)
  have back := div.minimal J (Ideal.comap_isPrime _ _)
    ⟨f,(iff _).mpr (dvd_refl _),fun z => p.ne_zero (by rw [z,map_zero])⟩ le
  exact ⟨f,hf,p,fun g => (show g∈I ↔ g∈J from ⟨fun h => back h,fun h => le h⟩).trans (iff g)⟩

theorem divisor_integral [CharZero K] (H : Chart R K P) (h : Positions P B)
    (d : Free D P.x P.y) (dc : ∀ t ∈ P.base, D (C t)=0) {A : Idx → K}
    (div : Divisor I) (tan : Tangent I (motion D A)) :
    ∃ f ∈ I, Prime (embed B f) ∧ (∀ g, g∈I ↔ embed B f ∣ embed B g) ∧
    ∃ J : Poly K, J≠0 ∧ motion D A J=0 ∧ embed B f ∣ J := by
  let : CharZero R := H.e.charZero
  let : Infinite R := Infinite.of_injective (Nat.cast : ℕ → R) Nat.cast_injective
  have hor : Horizontal I := fun _ n => horizontal H h d dc div tan n
  obtain ⟨f,hf,p,loc⟩ := localized_equation (clears_velocity H h d dc) hor div
  obtain ⟨q,hq,eq⟩ := tan f hf
  have st := (loc q).mp hq
  rw [eq] at st
  obtain ⟨J,divides,nJ,inv⟩ := integral_multiple H d dc A p.ne_zero st
  exact ⟨f,hf,p,loc,J,nJ,inv,divides⟩

#print axioms divisor_integral
end
end Three
