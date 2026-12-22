import RateSharpFinal

/-! Pure powers replaced by polynomials of lower total degree give a finite spanning set, over any coefficient ring. -/
namespace Three.SampleFinite
noncomputable section
open MvPolynomial
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} [Fintype ι]
    {D : ℕ} {b : ι → MvPolynomial ι R} {F : MvPolynomial ι R →ₐ[R] A}


def box (D : ℕ) (F : MvPolynomial ι R →ₐ[R] A) :=
  Set.range fun d : ι → Fin D =>
    F (monomial (Finsupp.equivFunOnFinite.symm fun i=>(d i).val) 1)

omit [Fintype ι] in
lemma lower (a : ι →₀ ℕ) (c : R) (f : MvPolynomial ι R) (k : f.totalDegree < D)
    (i : ι) :
    (monomial a c*f).totalDegree < Finsupp.degree (a+Finsupp.single i D) := by
  rw [map_add,Finsupp.degree_single]
  apply (totalDegree_mul _ _).trans_lt
  exact Nat.add_lt_add_of_le_of_lt (totalDegree_monomial_le _ _) k

lemma spans (k : ∀ i,(b i).totalDegree<D) (h : ∀ i,F (X i ^ D)=F (b i))
    (p : MvPolynomial ι R) : F p ∈ Submodule.span R (box D F) := by
  classical
  suffices ∀ n : ℕ,∀ f : MvPolynomial ι R,f.totalDegree ≤ n →
      F f ∈ Submodule.span R (box D F) from this _ p le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f e
    rw [f.as_sum,map_sum]
    refine Submodule.sum_mem _ fun a r=>?_
    by_cases y : ∀ i,a i<D
    · let w : ι → Fin D:=fun i=>⟨a i,y i⟩
      have u : F (monomial a 1)∈Submodule.span R (box D F) := by
        apply Submodule.subset_span
        refine ⟨w,?_⟩
        have hw : (fun i => (w i).val) = Finsupp.equivFunOnFinite a := rfl
        dsimp only
        rw [hw,Equiv.symm_apply_apply]
      have w':=(Submodule.span R (box D F)).smul_mem (f.coeff a) u
      rw [←map_smul,←map_smul,smul_eq_mul,mul_one] at w'
      exact w'
    push Not at y
    obtain ⟨i,l⟩:=y
    have v : Finsupp.single i D≤a:=Finsupp.single_le_iff.mpr l
    let c:=a-Finsupp.single i D
    have u : c+Finsupp.single i D=a:=tsub_add_cancel_of_le v
    have g:=lower c (f.coeff a) (b i) (k i) i
    rw [u] at g
    have j : Finsupp.degree a≤f.totalDegree:=le_totalDegree r
    have w:=ih _ (g.trans_le (j.trans e)) _ le_rfl
    rw [map_mul,←h i,←map_mul,←monomial_add_single,u] at w
    exact w

theorem finite (k : ∀ i,(b i).totalDegree<D) (h : ∀ i,F (X i ^ D)=F (b i))
    (v : Function.Surjective F) : Module.Finite R A := by
  have y : Submodule.span R (box D F)=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨p,rfl⟩:=v x
    exact spans k h p
  exact ⟨y ▸ Submodule.fg_span (R:=R) (s:=box D F) (Set.finite_range _)⟩

end
end Three.SampleFinite
