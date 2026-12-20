import JointHorizontal

/-! An affine retraction onto the fiber of three independent homogeneous
linear forms, and its action on velocity polynomials. -/
namespace Three
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] {L : V (Poly E)}

structure SectionL (L : V (Poly E)) where
  lin : WeightV 1 L
  axis : Fin 3 → Vel E
  dual (i) : eval (axis i) ∘ L=unit i

namespace SectionL

lemma exists_section (d : WeightV 1 L) (h : Onto L) : Nonempty (SectionL L) := by
  choose t k using fun i => h (unit i)
  exact ⟨⟨d,t,k⟩⟩
variable (s : SectionL L) (z : V E)
def vars (j : Idx) : Poly E :=
  X j - ∑ i : Fin 3, (L i-C (z i))*C (s.axis i j)
def project := eval₂Hom (C : E →+* Poly E) (s.vars z)
lemma proj_C (a) : s.project z (C a)=C a := eval₂Hom_C _ _ _
lemma proj_X (j) : s.project z (X j)=s.vars z j := eval₂Hom_X' _ _ _

lemma agrees {A : Type} [CommRing A] {φ : Poly E →+* A}
    (h : ∀ i, φ (L i)=φ (C (z i))) : φ.comp (s.project z)=φ := by
  apply MvPolynomial.ringHom_ext
  · intro a;rw [RingHom.comp_apply,proj_C]
  intro j
  rw [RingHom.comp_apply,proj_X,vars,map_sub,map_sum]
  simp only [map_mul,map_sub,h,sub_self,zero_mul,Finset.sum_const_zero,sub_zero]

lemma vars_at (v : Vel E) :
    eval v ∘ s.vars z=v-∑ i : Fin 3, (eval v (L i)-z i) • s.axis i := by
  funext j
  simp only [Function.comp_apply,vars,map_sub,map_sum,eval_X,map_mul,eval_C,
    Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma hits [Infinite E] (i) : s.project z (L i)=C (z i) := by
  apply MvPolynomial.funext
  intro x
  have k : (eval x).comp (s.project z)=eval (eval x ∘ s.vars z) := by
    apply MvPolynomial.ringHom_ext
    · intro c;rw [RingHom.comp_apply,proj_C,eval_C,eval_C]
    intro j;rw [RingHom.comp_apply,proj_X,eval_X];rfl
  have e (j) : linTriple L s.lin (s.axis j)=unit j :=
    (linTriple_apply _ _ _).trans (s.dual j)
  rw [←RingHom.comp_apply,k,eval_C]
  change (eval (eval x ∘ s.vars z) ∘ L) i=_
  rw [←linTriple_apply L s.lin,s.vars_at,map_sub,map_sum,linTriple_apply L s.lin x]
  simp [map_smul,e,Finset.sum_apply,unit]

lemma degree_vars (j) : (s.vars z j).totalDegree≤1 := by
  apply (totalDegree_sub _ _).trans
  apply max_le (by simp)
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero]
  exact (totalDegree_sub _ _).trans (max_le (s.lin i).totalDegree_le (by simp))

lemma degree (f : Poly E) : (s.project z f).totalDegree≤f.totalDegree := by
  have term (u) (a : E) : (s.project z (monomial u a)).totalDegree≤
      (monomial (σ:=Idx) u a).totalDegree := by
    apply induction_on_monomial (motive:=fun p : Poly E =>
      (s.project z p).totalDegree≤p.totalDegree)
    · intro b;rw [proj_C]
    intro p i g
    by_cases e : p=0
    · simp [e]
    rw [map_mul,proj_X,totalDegree_mul_of_isDomain e (X_ne_zero _),totalDegree_X]
    exact (totalDegree_mul _ _).trans (add_le_add g (s.degree_vars z i))
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m h
  exact (term _ _).trans ((totalDegree_monomial_le _ _).trans (le_totalDegree h))
end SectionL
end
end Three
