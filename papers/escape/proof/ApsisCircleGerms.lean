import LineCompleteFinal

/-! A polynomial at a generic real point can be evaluated on each representative. -/
namespace Three.ApsisCircle
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Filter Polynomial
variable {E : Type} [Field E] {c : ℝ →+* E} {x : E} {U : Ultrafilter State}


abbrev K (U : Ultrafilter State) := Germ (U : Filter State) ℝ
abbrev embed (U : Ultrafilter State) := scalar (germAt U)

lemma scalar_eq (r : ℝ) : embed U r=(↑(fun _ : State => r) : K U) := by
  change (↑(fun x : State => observe x (sc r)) : K U) = _
  refine Germ.coe_eq.mpr (Eventually.of_forall fun x => ?_)
  change observe x (sc r)=r
  rw [observe,sample,sc,RingHom.comp_apply,MvPolynomial.eval₂Hom_C]
  change pick x.1 (line r)=r
  rw [pick]
  split <;> exact value_line _ _

lemma value_eq (f : State → ℝ) (p : Polynomial ℝ) :
    eval₂ (embed U) (↑f : K U) p=(↑(fun i : State => p.eval (f i)) : K U) := by
  induction p using Polynomial.induction_on' with
  | add p q i j =>
    rw [eval₂_add,i,j,←Germ.coe_add,Germ.coe_eq]
    exact Eventually.of_forall fun _ => (eval_add).symm
  | monomial n r =>
    rw [eval₂_monomial,scalar_eq,←Germ.coe_pow,←Germ.coe_mul,Germ.coe_eq]
    exact Eventually.of_forall fun _ => (eval_monomial).symm

lemma eventual_value (f : State → ℝ) (s : Finset ℝ)
    (h : ∀ᶠ i in (U : Filter State), f i∈s) : ∃ r : ℝ, ∀ᶠ i in (U : Filter State), f i=r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨_,z⟩ := h.exists
    exact (Finset.notMem_empty _ z).elim
  | @insert a s _ ih =>
    simp only [Finset.mem_insert] at h
    rcases Ultrafilter.eventually_or.mp h with e|e
    · exact ⟨a,e⟩
    exact ih e

end
end Three.ApsisCircle
