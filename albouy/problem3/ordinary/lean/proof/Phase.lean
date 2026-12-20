import Motion

/-!
# The unlocalized position ring

Any subring B of the position field containing the constants,
Cartesian coordinates, and three distance roots suffices. This includes
the collision-free coordinate ring with all three roots inverted.
-/
namespace Three
noncomputable section
open MvPolynomial SquareClasses
variable {R K : Type*} [Field R] [Field K] {P : Cover K}

/-- Coordinates and distance generators that belong to the position ring. -/
structure Positions (P : Cover K) (B : Subring K) : Prop where
  const : P.base ≤ B
  x (i) : P.x i∈B
  y (i) : P.y i∈B
  a : P.a∈B
  b : P.b∈B
  c : P.c∈B

namespace Chart
variable (H : Chart R K P) {B : Subring K}

lemma atQ_mem (h : Positions P B) (p : Poly R) : H.atQ p∈B := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    unfold atQ
    rw [eval₂Hom_C]
    apply h.const
    rw [←H.base]
    exact ⟨r,rfl⟩
  | add p q hp hq => rw [map_add];exact B.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    apply B.mul_mem hp
    unfold atQ
    rw [eval₂Hom_X']
    cases i with
    | inl j => exact h.x j
    | inr j => exact h.y j

lemma scalar_of_raw {x : K} (e : C x∈H.L) : ∃ p, H.atQ p=x := by
  obtain ⟨p,hp⟩ := e
  refine ⟨MvPolynomial.map (eval (0:Idx → R)) p,?_⟩
  rw [H.eval_comm,hp,eval_C]

def overPosition (h : Positions P B) : Subring K where
  carrier := {a | ∃ p, H.atQ p≠0 ∧ H.atQ p*a ∈ B}
  zero_mem' := ⟨1,by simp,by simp⟩
  one_mem' := ⟨1,by simp,by simp⟩
  neg_mem' := by
    rintro a ⟨p,np,e⟩
    exact ⟨p,np,by rw [mul_neg];exact B.neg_mem e⟩
  add_mem' := by
    rintro a b ⟨p,np,e⟩ ⟨q,nq,f⟩
    refine ⟨p*q,by rw [map_mul];exact mul_ne_zero np nq,?_⟩
    rw [map_mul,show H.atQ p*H.atQ q*(a+b)=H.atQ q*(H.atQ p*a)+H.atQ p*(H.atQ q*b) by ring]
    exact B.add_mem (B.mul_mem (H.atQ_mem h q) e)
      (B.mul_mem (H.atQ_mem h p) f)
  mul_mem' := by
    rintro a b ⟨p,np,e⟩ ⟨q,nq,f⟩
    exact ⟨p*q,by rw [map_mul];exact mul_ne_zero np nq,by rw [map_mul,mul_mul_mul_comm];exact B.mul_mem e f⟩

lemma contains (h : Positions P B) : B ≤ H.overPosition h :=
  fun _ m => ⟨1,by simp,by simpa using m⟩

lemma rats_le (h : Positions P B) : H.rats ≤ H.overPosition h := by
  rintro a ⟨b,nb,mb,ba⟩
  rw [←map_mul] at ba
  obtain ⟨p,ep⟩ := H.scalar_of_raw mb
  obtain ⟨q,eq⟩ := H.scalar_of_raw ba
  exact ⟨p,ep.trans_ne nb,by rw [ep,←eq];exact H.atQ_mem h q⟩

/-- Every element of K has a denominator in the raw Cartesian ring.
No normality or integral closure assumption on the position ring. -/
theorem clears [CharZero K] (h : Positions P B)
    {D : Poly K → Poly K} (d : Free D P.x P.y) (dc : ∀ t ∈ P.base, D (C t)=0)
    (x : K) : ∃ p, H.atQ p≠0 ∧ H.atQ p*x ∈ B := by
  have s := H.independent d dc
  exact tower_le s (H.rats_le h) (H.contains h h.a) (H.contains h h.b)
    (H.contains h h.c) (H.holds.all s x)
end Chart

abbrev embed (B : Subring K) : Poly B →+* Poly K := MvPolynomial.map B.subtype
lemma embed_inj (B : Subring K) : Function.Injective (embed B) :=
  MvPolynomial.map_injective B.subtype Subtype.val_injective

/-- A nonzero prime minimal among nonzero primes. Over a domain,
this is exactly the height-one condition. -/
structure Divisor {A : Type*} [CommRing A] (I : Ideal A) : Prop where
  prime : I.IsPrime
  nz : ∃ t∈I, t≠0
  minimal (J : Ideal A) : J.IsPrime → (∃ t∈J, t≠0) → J ≤ I → I ≤ J

/-- Exact tangency of the prime ideal under the indicated dynamics.
All identities are in the injectively embedded polynomial ring. -/
def Tangent {B : Subring K} (I : Ideal (Poly B)) (M : Poly K → Poly K) : Prop :=
  ∀ p ∈ I, ∃ q∈I, embed B q=M (embed B p)

#print axioms Chart.clears
end
end Three
