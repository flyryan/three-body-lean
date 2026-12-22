import Filter
/-! A polynomial in velocities with only position denominators and
raw free derivative cannot have a genuine position denominator. -/
namespace Three.Chart
noncomputable section
open MvPolynomial
variable {R K : Type*} [Field R] [Field K] {P : Cover K} (H : Chart R K P)
    {D : Poly K → Poly K}

lemma reduced {f : Poly K} (rep : f∈scaled H.L) :
    ∃ (p q : Raw R) (a : K), a≠0 ∧ H.lift p=C a ∧ H.lift q=C a*f ∧
      IsRelPrime p q := by
  classical
  let S (n : ℕ) := ∃ (p q : Raw R) (a : K), a≠0 ∧ H.lift p=C a ∧
    H.lift q=C a*f ∧ p.totalDegree=n
  have some : ∃ n, S n := by
    obtain ⟨b,nb,⟨p,e⟩,q,h⟩ := rep
    exact ⟨_,p,q,b,nb,e,h,rfl⟩
  obtain ⟨p,q,a,na,ep,eq,hp⟩ := Nat.find_spec some
  refine ⟨p,q,a,na,ep,eq,?_⟩
  intro d hd hq
  have div : H.lift d ∣ C a := ep ▸ map_dvd H.lift hd
  obtain ⟨k,dk,ek⟩ := (dvd_C_iff_exists na).mp div
  have nk : k≠0 := ne_zero_of_dvd_ne_zero na dk
  have np : p≠0 := fun nz => (C_ne_zero.mpr na : (C a:Poly K)≠0) (by rw [←ep,nz,map_zero])
  obtain ⟨r,er⟩ := hd
  obtain ⟨s,es⟩ := hq
  rw [er] at np ep hp
  rw [es] at eq
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul np) (right_ne_zero_of_mul np)] at hp
  rw [map_mul,ek] at ep eq
  have u : H.lift r=C (k⁻¹*a) := by
    rw [map_mul,←ep,←mul_assoc,←map_mul,inv_mul_cancel₀ nk,map_one,one_mul]
  have v : H.lift s=C (k⁻¹*a)*f := by
    rw [map_mul,mul_assoc,←eq,←mul_assoc,←map_mul,inv_mul_cancel₀ nk,map_one,one_mul]
  have le := Nat.find_min' some (show S r.totalDegree from
    ⟨r,s,k⁻¹*a,mul_ne_zero (inv_ne_zero nk) na,u,v,rfl⟩)
  exact lift_constant H nk (by omega) ek

lemma constant_raw [CharZero K] (d : Free D P.x P.y)
    (dc : ∀ t∈P.base, D (C t)=0) {x} (h : C x∈H.L) (z : D (C x)=0) :
    x∈P.base := by
  let : CharZero R := H.e.charZero
  obtain ⟨p,e⟩ := H.scalar_of_raw h
  have h0 (i) : pderiv i p=0 := by
    apply H.atQ_injective d dc
    rw [←diff_at H d dc,e,z,map_zero,map_zero]
  rw [no_partial h0,atQ,eval₂Hom_C] at e
  rw [←H.base]
  exact ⟨_,e⟩

theorem primitive [CharZero K] (d : Free D P.x P.y)
    (dc : ∀ t∈P.base, D (C t)=0) {f} (h : f∈scaled H.L) (der : D f∈H.L) :
    f∈H.L := by
  let : CharZero R := H.e.charZero
  let : Infinite R := Infinite.of_injective (Nat.cast : ℕ → R) Nat.cast_injective
  obtain ⟨p,q,a,na,ep,eq,rel⟩ := H.reduced h
  obtain ⟨r,er⟩ := der
  have dv : p ∣ stream p*q := by
    refine ⟨stream q-p*r,?_⟩
    apply H.injective d dc
    rw [map_mul,map_mul,map_sub,map_mul,←lift_der H d dc,←lift_der H d dc,ep,eq,er,prodD d.rule]
    ring
  have s : stream p=0 := by
    by_contra ne
    exact (not_le.mpr (stream_drop ne))
      (totalDegree_le_of_dvd_of_isDomain (rel.dvd_of_dvd_mul_right dv) ne)
  have z : D (C a)=0 := by rw [←ep,lift_der H d dc,s,map_zero]
  have c := H.constant_raw d dc (show C a∈H.L from ⟨_,ep⟩) z
  have v : a⁻¹∈P.base := by
    rw [←H.base] at c ⊢
    obtain ⟨t,rfl⟩ := c
    exact ⟨t⁻¹,map_inv₀ _ _⟩
  have good := H.L.mul_mem (H.constant v) (show C a*f∈H.L from ⟨_,eq⟩)
  rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ na,map_one,one_mul] at good

lemma closed (d : Free D P.x P.y) (dc : ∀ t∈P.base, D (C t)=0)
    {f} (h : f∈H.L) : D f∈H.L := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨stream p,(lift_der H d dc p).symm⟩

lemma scaled_closed (d : Free D P.x P.y) (dc : ∀ t∈P.base, D (C t)=0)
    {f} (h : f∈scaled H.L) : D f∈scaled H.L := by
  obtain ⟨a,na,hc,hf⟩ := h
  refine ⟨a*a,mul_ne_zero na na,by rw [map_mul];exact H.L.mul_mem hc hc,?_⟩
  have x := H.L.sub_mem (H.L.mul_mem hc (H.closed d dc hf)) (H.L.mul_mem (H.closed d dc hc) hf)
  rw [prodD d.rule] at x
  rw [map_mul,show C a*C a*D f=C a*(D (C a)*f+C a*D f)-D (C a)*(C a*f) by ring]
  exact x

theorem twice_raw [CharZero K] (d : Free D P.x P.y)
    (dc : ∀ t∈P.base, D (C t)=0) {f} (h : f∈scaled H.L) (z : D (D f)=0) :
    f∈H.L :=
  H.primitive d dc h (H.primitive d dc (H.scaled_closed d dc h) (z ▸ H.L.zero_mem))

#print axioms twice_raw
end
end Three.Chart
