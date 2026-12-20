import PlanePrimitive

/-! The raw coefficient ring is closed under the polynomial drift. -/
namespace Three.ZPlane
noncomputable section

def kept {A : Type*} [CommRing A] (S : Subring A) {D : A → A} (d : Law D) :
    Subring A where
  carrier := {x | x∈S ∧ D x∈S}
  zero_mem' := ⟨S.zero_mem,d.zero.symm ▸ S.zero_mem⟩
  one_mem' := ⟨S.one_mem,d.one.symm ▸ S.zero_mem⟩
  add_mem' := by
    rintro x y ⟨u,v⟩ ⟨b,c⟩
    exact ⟨S.add_mem u b,by rw [d.add];exact S.add_mem v c⟩
  neg_mem' := by
    rintro x ⟨u,v⟩
    exact ⟨S.neg_mem u,by rw [d.neg];exact S.neg_mem v⟩
  mul_mem' := by
    rintro x y ⟨u,v⟩ ⟨b,c⟩
    exact ⟨S.mul_mem u b,by rw [prodD d];exact S.add_mem (S.mul_mem v b) (S.mul_mem u c)⟩

namespace Body
open Polynomial
variable {k K : Type*} [Field k] [Field K] {P : Body K} {ι : k →+* K}
  {D : K[X] → K[X]}

def raw (P : Body K) (ι : k →+* K) := (mapRingHom (P.table ι)).range

lemma raw_constant {x : K} (h : x∈ι.range) : C x∈P.raw ι := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨C (MvPolynomial.C a),?_⟩
  change Polynomial.map _ _=_
  rw [map_C,table,MvPolynomial.eval₂Hom_C]
lemma raw_position (i) : C (P.cols i)∈P.raw ι := by
  refine ⟨C (MvPolynomial.X i),?_⟩
  change Polynomial.map _ _=_
  rw [map_C,table,MvPolynomial.eval₂Hom_X']
lemma raw_param : (X : K[X])∈P.raw ι := ⟨X,map_X _⟩

lemma raw_le (L : Subring K[X]) (c : ∀ x∈ι.range, C x∈L)
    (v : ∀ i, C (P.cols i)∈L) (z : X∈L) : P.raw ι ≤ L := by
  have inc (p) : C (P.table ι p)∈L := by
    unfold table
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂Hom_C];exact c _ ⟨a,rfl⟩
    | add p q hp hq => rw [map_add,map_add];exact L.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul,map_mul,MvPolynomial.eval₂Hom_X']
      exact L.mul_mem hp (v i)
  rintro _ ⟨p,rfl⟩
  change Polynomial.map (P.table ι) p∈L
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add];exact L.add_mem hp hq
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X]
    exact L.mul_mem (inc a) (L.pow_mem z n)

lemma Flow.raw_closed (d : P.Flow ι.range D) : ∀ x∈P.raw ι, D x∈P.raw ι := by
  let L := P.raw ι
  have x : C P.x∈L := raw_position 0
  have r : C P.r∈L := raw_position 1
  have y : C P.y∈L := raw_position 2
  have v : C P.d∈L := raw_position 3
  have z : X∈L := raw_param
  have b := L.sub_mem r (L.mul_mem z x)
  have c := L.add_mem y (L.mul_mem z v)
  have u : L ≤ kept L d.law := by
    apply raw_le
    · intro x m
      exact ⟨raw_constant m,by rw [d.base _ m];exact L.zero_mem⟩
    · intro i
      refine ⟨raw_position i,?_⟩
      fin_cases i
      · exact d.dx.symm ▸ b
      · exact d.dr.symm ▸ L.mul_mem z b
      · exact d.dy.symm ▸ L.mul_mem (L.neg_mem z) c
      · exact d.dd.symm ▸ c
    · exact ⟨z,d.param.symm ▸ L.zero_mem⟩
  exact fun _ hx => (u hx).2

end Body
end
end Three.ZPlane
