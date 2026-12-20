import Separate
import Along

/-! Clearing denominators on generators controls the velocity degree
shift uniformly on the entire polynomial algebra. -/
namespace Three
noncomputable section
open MvPolynomial

section clear
variable {E : Type*} [Field E] {ι : Type*}

theorem clear_many (A : Type*) [CommRing A] [IsDomain A] [Algebra A E]
    [IsFractionRing A E] (x : ι → E) (l : Finset ι) :
    ∃ b : A, b≠0 ∧ ∀ i∈l, algebraMap A E b*x i ∈ (algebraMap A E).range := by
  classical
  let ψ := algebraMap A E
  induction l using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,fun _ h => False.elim ((Finset.notMem_empty _) h)⟩
  | @insert i l _ ih =>
    obtain ⟨b,nb,h⟩ := ih
    obtain ⟨p,q,hq,pq⟩ := IsFractionRing.div_surjective A (x i)
    have n : q≠0 := nonZeroDivisors.ne_zero hq
    have nz : ψ q≠0 := (map_ne_zero_iff ψ (IsFractionRing.injective A E)).mpr n
    refine ⟨b*q,mul_ne_zero nb n,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|e
    · exact ⟨b*p,by rw [map_mul,map_mul,mul_assoc,←pq,mul_div_cancel₀ _ nz]⟩
    · obtain ⟨p,hp⟩ := h j e
      exact ⟨q*p,by rw [map_mul,hp,map_mul];ring⟩

end clear

variable {K E : Type*} [Field K] [Field E] {P : Cover K} {D : Poly K → Poly K}

abbrev Fr (K : Type*) [Field K] := FractionRing (Poly K)
abbrev inc (K : Type*) [Field K] := algebraMap (Poly K) (Fr K)
theorem inc_inj (K : Type*) [Field K] : Function.Injective (inc K) :=
  IsFractionRing.injective _ _

theorem clear_law [CharZero K] (d : Free D P.x P.y)
    (dc : ∀ a∈P.base, D (C a)=0) {U : Fr K → Fr K} (u : Law U)
    (uc : ∀ a∈P.base, U (inc K (C a))=0) :
    ∃ Z : Poly K → Poly K, Law Z ∧
      (∃ n, ∀ p, (Z p).totalDegree ≤ p.totalDegree+n) ∧
      ∃ b : Poly K, b≠0 ∧ ∀ p, inc K (Z p)=inc K b*U (inc K p) := by
  let t : Idx ⊕ Idx → Fr K := U ∘ inc K ∘ Sum.elim P.pos X
  obtain ⟨b,nb,h⟩ := clear_many (Poly K) t Finset.univ
  choose q hq using fun i => (show ∃ a, inc K a=inc K b*U (inc K (P.pos i)) from
    h (Sum.inl i) (Finset.mem_univ _))
  choose v hv using fun i => (show ∃ a, inc K a=inc K b*U (inc K (X i)) from
    h (Sum.inr i) (Finset.mem_univ _))
  refine ⟨along D q v,along_law d.rule q v,along_bound d dc q v,b,nb,?_⟩
  have z : Rule (inc K) (inc K ∘ along D q v) := (along_law d.rule q v).post (inc K)
  have w : Rule (inc K) (fun p => inc K b * U (inc K p)) := (u.pre (inc K)).scale _
  have e : (inc K ∘ along D q v)=(fun p => inc K b * U (inc K p)) := by
    apply Rule.coordinates (P:=P) z w
    · intro a ha
      rw [Function.comp_apply,along_base d.rule _ _ (dc _ ha),map_zero,uc _ ha,mul_zero]
    · intro i
      rw [Function.comp_apply,along_q d,hq]
    · intro i
      rw [Function.comp_apply,along_v d.vel,hv]
  exact congrFun e

end
end Three

namespace Three
noncomputable section
open MvPolynomial
variable {K : Type*} [Field K] {P : Cover K} {D : Poly K → Poly K}

theorem detect [CharZero K] (d : Free D P.x P.y)
    (dc : ∀ a∈P.base, D (C a)=0)
    (S : Subring (Poly K)) (c : ∀ a∈P.base, C a∈S)
    (f J : Poly K) (nj : J≠0) (dv : f ∣ J)
    (dense : ∀ a∈S, f ∣ a → a=0) :
    ∃ Z : Poly K → Poly K, Law Z ∧
      (∃ n, ∀ p, (Z p).totalDegree ≤ p.totalDegree+n) ∧
      (∀ a∈S, Z a=0) ∧ Z J≠0 ∧ J.totalDegree ≤ (Z J).totalDegree := by
  obtain ⟨U,u,uc,uj⟩ := separate (inc K) (inc_inj K) S f J nj dv dense
  obtain ⟨W,w,⟨n,bound⟩,b,nb,eq⟩ :=
    clear_law d dc u (fun a ha => uc _ (c a ha))
  have wb : W J=b := inc_inj K ((eq J).trans (by rw [uj,mul_one]))
  let i : Idx := Sum.inl 0
  let t : Poly K := X i ^ J.totalDegree
  have nt : t ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have tt : t.totalDegree=J.totalDegree := totalDegree_X_pow _ _
  refine ⟨fun p => t*W p,w.scale _,⟨n+t.totalDegree,?_⟩,?_,?_,?_⟩
  · intro p
    exact (totalDegree_mul _ _).trans (by have := bound p;omega)
  · intro p hp
    have z := inc_inj K (show inc K (W p)=inc K 0 by rw [eq,uc _ hp,mul_zero,map_zero])
    change t*W p=0
    rw [z,mul_zero]
  · change t*W J≠0
    rw [wb];exact mul_ne_zero nt nb
  · change _ ≤ (t*W J).totalDegree
    rw [wb,totalDegree_mul_of_isDomain nt nb,tt];omega

#print axioms detect
end
end Three
