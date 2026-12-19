import CartesianParts

/-! Lifting an ordinary point to a prime of an ideal on the distance
cover. All three squared distances are units at the original point. -/
namespace Three
noncomputable section
section
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {B : Subalgebra R A} (M : Submonoid B)

def fracs : Subring A where
  carrier := {x | ∃ u ∈ M, x*u.val ∈ B}
  zero_mem' := ⟨1,M.one_mem,by rw [zero_mul];exact B.zero_mem⟩
  one_mem' := ⟨1,M.one_mem,by rw [one_mul];exact B.one_mem⟩
  neg_mem' := by
    rintro x ⟨u,a,b⟩
    exact ⟨u,a,by rw [neg_mul];exact B.neg_mem b⟩
  add_mem' := by
    rintro x y ⟨u,a,b⟩ ⟨v,i,j⟩
    refine ⟨u*v,M.mul_mem a i,?_⟩
    change (x+y)*(u.val*v.val)∈B
    rw [show (x+y)*(u.val*v.val)=x*u.val*v.val+y*v.val*u.val by ring]
    exact B.add_mem (B.mul_mem b v.2) (B.mul_mem j u.2)
  mul_mem' := by
    rintro x y ⟨u,a,b⟩ ⟨v,i,j⟩
    refine ⟨u*v,M.mul_mem a i,?_⟩
    change x*y*(u.val*v.val)∈B
    rw [show x*y*(u.val*v.val)=x*u.val*(y*v.val) by ring]
    exact B.mul_mem b j

lemma fracs_of_mem {x : A} (e : x∈B) : x∈fracs M :=
  ⟨1,M.one_mem,by change x*1∈B;rwa [mul_one]⟩

lemma fracs_local (u : ∀ x∈M, IsUnit x.val) (h : ∀ x, x∈fracs M) : IsLocalization M A := by
  rw [isLocalization_iff]
  refine ⟨fun x => u _ x.2,?_,?_⟩
  · intro x
    obtain ⟨b,k,e⟩ := h x
    exact ⟨(⟨_,e⟩,⟨b,k⟩),rfl⟩
  · intro x y e
    exact ⟨1,congrArg (fun a : B => (1:M).val*a) (Subtype.ext e)⟩

lemma fracs_prime (u : ∀ x∈M, IsUnit x.val) (h : ∀ x, x∈fracs M)
    {J : Ideal B} (j : J.IsPrime) (d : ∀ x∈M, x∉J) {I : Ideal A} (k : I.under B≤J) :
    ∃ P : Ideal A, P.IsPrime ∧ I≤P ∧ P.under B=J := by
  let := fracs_local M u h
  have g : Disjoint (M : Set B) J := Set.disjoint_left.mpr (fun _ t => d _ t)
  exact ⟨_,IsLocalization.isPrime_of_isPrime_disjoint M A J j g,
    (IsLocalization.map_under M A I).symm.le.trans (Ideal.map_mono k),
    IsLocalization.under_map_of_isPrime_disjoint M A j g⟩
end

namespace RealPhase
open MvPolynomial
local instance : Algebra CartesianRing Phase := cartIn.toAlgebra
abbrev PositionsClosure := integralClosure CartesianRing Phase

lemma lift_regular {I : Ideal Phase} {p : Ideal CartesianRing} (a : p.IsPrime)
    (k : I.comap cartIn≤p)
    (ok : ∀ e : Edge, (sumAlgEquiv ℝ Idx Idx).symm (C (square e))∉p) :
    ∃ P : Ideal Phase, P.IsPrime ∧ I≤P ∧ P.comap cartIn=p := by
  let B := PositionsClosure
  obtain ⟨J,sub,j,w⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (I.under B) k
  let M : Submonoid B := (IsUnit.submonoid Phase).comap (algebraMap B Phase) ⊓ J.primeCompl
  have inc (x) : cartIn x∈fracs M := fracs_of_mem M (B.algebraMap_mem x)
  have atom (e) : rootVar e∈B := integral_radius e
  have r (e) : (⟨rootVar e,atom e⟩:B)∈M := by
    refine ⟨root_unit e,?_⟩
    intro h
    apply ok e
    rw [←w]
    change algebraMap CartesianRing B _∈J
    have x : algebraMap CartesianRing B ((sumAlgEquiv ℝ Idx Idx).symm (C (square e)))=
        (⟨rootVar e,atom e⟩:B)^2 := Subtype.ext (cart_square e)
    rw [x,pow_two]
    exact J.mul_mem_left _ h
  have v : ∀ x, x∈fracs M := by
    apply whole
    · intro x;rw [←cart_c];exact inc _
    · intro i;rw [←cart_q];exact inc _
    · intro i;rw [←cart_v];exact inc _
    · exact fun e => fracs_of_mem M (atom e)
    intro e
    refine ⟨_,r e,?_⟩
    change invVar e*rootVar e∈B
    rw [mul_comm,inverses];exact B.one_mem
  obtain ⟨P,u,l,q⟩ := fracs_prime M (fun _ g => g.1) v j (fun _ g => g.2) sub
  exact ⟨P,u,l,by rw [←w,←q];rfl⟩

#print axioms lift_regular
end RealPhase
end
end Three
