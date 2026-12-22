import SampleRuleOrder

/-! Finite sums and polynomial evaluations of measured quantities. -/
namespace Three.SampleTerm
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit SampleTerm
variable {ι κ : Type} {f g : Signal ι}


theorem Term.sum {F : κ → Signal ι} (u : Finset κ) (a : ∀ i ∈ u, Term (F i)) :
    Term (fun s t x => ∑ i ∈ u,F i s t x) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Term.const _
  | @insert j u h ih =>
    simp only [Finset.sum_insert h]
    exact (a j (Finset.mem_insert_self ..)).add (ih fun i b => a i (Finset.mem_insert_of_mem b))

theorem Term.evaluate {F : κ → Signal ι} (a : ∀ i,Term (F i)) (p : MvPolynomial κ ℝ) :
    Term (fun s t x => eval (fun i => F i s t x) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [eval_C]; exact Term.const _
  | add _ _ h k => simp only [map_add]; exact h.add k
  | mul_X _ i h => simp only [map_mul,eval_X]; exact h.mul (a i)

end
end Three.SampleTerm
