import Stream

/-!
# The free-motion lemma in all six velocity variables

Once signs have been removed, choose a scalar multiple with least
position degree. A common position divisor would yield a smaller
multiple. Thus divisibility after localization descends to the raw
polynomial ring, where the free derivative lowers position degree.
-/
namespace Three
noncomputable section
open MvPolynomial
variable {K R : Type*} [Field K] [Field R] {P : Cover K}

lemma scalar_prim {f : Poly K} (nf : f≠0) (H : Chart R K P)
    (rep : ∃ b : K, b≠0 ∧ C b*f∈H.L) :
    ∃ (p : Raw R) (b : K), b≠0 ∧ H.lift p=C b*f ∧
      ∀ (q : Raw R) (a : K), a≠0 → H.lift q=C a → IsRelPrime p q := by
  classical
  let S (n : ℕ) := ∃ (p : Raw R) (b : K), b≠0 ∧ H.lift p=C b*f ∧ p.totalDegree=n
  have some : ∃ n, S n := by
    obtain ⟨b,nb,p,s⟩ := rep
    exact ⟨_,p,b,nb,s,rfl⟩
  obtain ⟨p,b,nb,e,hp⟩ := Nat.find_spec some
  refine ⟨p,b,nb,e,?_⟩
  intro q a na eq d hd hq
  have div : H.lift d ∣ C a := eq ▸ (map_dvd H.lift hq)
  obtain ⟨k,dk,ek⟩ := (dvd_C_iff_exists na).mp div
  have nk : k≠0 := ne_zero_of_dvd_ne_zero na dk
  obtain ⟨r,er⟩ := hd
  have np : p≠0 := by
    intro bad
    have n := mul_ne_zero (C_ne_zero.mpr nb : (C b : Poly K) ≠ 0) nf
    exact n (by rw [←e,bad,map_zero])
  rw [er] at e np hp
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul np) (right_ne_zero_of_mul np)] at hp
  rw [map_mul,ek] at e
  have small : H.lift r=C (k⁻¹*b)*f := by
    rw [map_mul,mul_assoc,←e,←mul_assoc,←map_mul,inv_mul_cancel₀ nk,map_one,one_mul]
  have le := Nat.find_min' some (show S r.totalDegree from
    ⟨r,k⁻¹*b,mul_ne_zero (inv_ne_zero nk) nb,small,rfl⟩)
  exact lift_constant H nk (by omega) ek

lemma stable_scale {D : Poly K → Poly K} (d : Law D) {f : Poly K}
    (stable : f∣D f) {b : K} (nb : b≠0) : C b*f ∣ D (C b*f) := by
  obtain ⟨a,e⟩ := stable
  refine ⟨C b⁻¹*D (C b)+a,?_⟩
  rw [prodD d,e]
  have inv : (C b : Poly K)*C b⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ nb,map_one]
  linear_combination -f*D (C b)*inv

lemma raw_quotient [CharZero K] (H : Chart R K P) (s : Independent P H.rats)
    {p q : Raw R} (np : H.lift p≠0) (div : H.lift p ∣ H.lift q) :
    ∃ (l m : Raw R) (a : K), a≠0 ∧ H.lift l=C a ∧ H.lift (l*q)=H.lift (p*m) := by
  obtain ⟨r,e⟩ := div
  have hr : Rigid P r := by
    intro σ t
    have rr := H.rigid (show H.lift q∈H.L from ⟨q,rfl⟩) σ t
    rw [e,map_mul,H.rigid (show H.lift p∈H.L from ⟨p,rfl⟩) σ t] at rr
    exact mul_left_cancel₀ np rr
  obtain ⟨a,na,⟨l,el⟩,m,em⟩ := H.of_rigid s hr
  exact ⟨l,m,a,na,el,by rw [map_mul,map_mul,el,em,e];ring⟩

/-- Every nonzero free invariant velocity polynomial is a scalar
multiple of a genuine polynomial first integral of the free derivative.
The derivative and its action on all the coordinate generators are
explicit inputs. No assumptions on free motion factors are made. -/
theorem full_free_motion [CharZero K] [Infinite R] (H : Chart R K P)
    {D : Poly K → Poly K} (d : Free D P.x P.y) (dc : ∀ t ∈ P.base, D (C t)=0)
    {f : Poly K} (nf : f≠0) (stable : f∣D f) :
    ∃ (b : K) (p : Raw R), b≠0 ∧ H.lift p=C b*f ∧ stream p=0 ∧ D (C b*f)=0 := by
  obtain ⟨p,b,nb,e,coprime⟩ := scalar_prim nf H (sign_clearing H d dc nf stable)
  have np : H.lift p≠0 := by rw [e];exact mul_ne_zero (C_ne_zero.mpr nb) nf
  have st : H.lift p ∣ H.lift (stream p) := by
    rw [←lift_der H d dc,e]
    exact stable_scale d.rule stable nb
  obtain ⟨l,m,a,na,el,eq⟩ := raw_quotient H (H.independent d dc) np st
  have dh : p ∣ stream p := (coprime l a na el).dvd_of_dvd_mul_left
    ⟨m,H.injective d dc eq⟩
  have sp : stream p=0 := by
    by_contra ne
    exact (not_le.mpr (stream_drop ne)) (totalDegree_le_of_dvd_of_isDomain dh ne)
  exact ⟨b,p,nb,e,sp,by rw [←e,lift_der H d dc,sp,map_zero]⟩

/-- The exact linear cofactor can be removed by the same scalar. -/
theorem remove_linear [CharZero K] [Infinite R] (H : Chart R K P)
    {D : Poly K → Poly K} (d : Free D P.x P.y) (dc : ∀ t ∈ P.base, D (C t)=0)
    {f a : Poly K} (nf : f≠0) (stable : D f=a*f) :
    ∃ b : K, b≠0 ∧ D (C b)= -(C b*a) := by
  obtain ⟨b,p,nb,_,_,z⟩ := full_free_motion H d dc nf ⟨a,stable.trans (mul_comm _ _)⟩
  refine ⟨b,nb,?_⟩
  rw [prodD d.rule,stable] at z
  apply mul_right_cancel₀ nf
  linear_combination z

#print axioms full_free_motion
#print axioms remove_linear
end
end Three
