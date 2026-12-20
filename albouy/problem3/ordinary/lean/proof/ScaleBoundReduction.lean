import NormalMotionFinal

/-! Factor a polynomial prime through its contracted coefficient domain. -/
namespace Three.ScaleBound
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Polynomial
variable {A : Type} [CommRing A] [IsNoetherianRing A] {P : Ideal A[X]}
open scoped nonZeroDivisors


abbrev base {A : Type} [CommRing A] (P : Ideal A[X]) := P.comap C
abbrev reduced {A : Type} [CommRing A] (P : Ideal A[X]) := A ⧸ base P
abbrev reduceBy {A : Type} [CommRing A] (P : Ideal A[X]) : A[X] →+* (reduced P)[X] :=
  mapRingHom (Ideal.Quotient.mk (base P))

omit [IsNoetherianRing A] in
lemma onto (P : Ideal A[X]) : Function.Surjective (reduceBy P) :=
  Polynomial.map_surjective _ Ideal.Quotient.mk_surjective

omit [IsNoetherianRing A] in
lemma ker (P : Ideal A[X]) : RingHom.ker (reduceBy P)≤P := by
  rw [reduceBy,Polynomial.ker_mapRingHom,Ideal.mk_ker]
  exact Ideal.map_comap_le

omit [IsNoetherianRing A] in
lemma base_prime (p : P.IsPrime) : (base P).IsPrime := Ideal.comap_isPrime _ _

omit [IsNoetherianRing A] in
lemma reduced_prime (p : P.IsPrime) : (P.map (reduceBy P)).IsPrime :=
  Ideal.map_isPrime_of_surjective (onto P) (ker P)

omit [IsNoetherianRing A] in
lemma still (P : Ideal A[X]) {x : A[X]} :
    reduceBy P x∈P.map (reduceBy P) ↔ x∈P := by
  rw [Ideal.mem_map_iff_of_surjective _ (onto P)]
  refine ⟨?_,fun g => ⟨_,g,rfl⟩⟩
  rintro ⟨y,b,v⟩
  have k : x-y∈RingHom.ker (reduceBy P) := by rw [RingHom.mem_ker,map_sub,v,sub_self]
  simpa using P.add_mem (ker P k) b

omit [IsNoetherianRing A] in
lemma disjoint (p : P.IsPrime) :
    Disjoint (↑(Submonoid.map C (reduced P)⁰) : Set (reduced P)[X]) ↑(P.map (reduceBy P)) := by
  have := base_prime p
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨y,t,rfl⟩ k
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective y
  apply nonZeroDivisors.ne_zero t
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change C w∈P
  apply (still P).mp
  change Polynomial.map (Ideal.Quotient.mk (base P)) (C w)∈_
  rw [map_C]
  exact k

end
end Three.ScaleBound
