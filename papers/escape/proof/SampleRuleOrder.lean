import SampleRuleTests

/-! Comparisons and finite conjunctions. -/
namespace Three.SampleTerm
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit SampleTerm
variable {ι κ : Type} {f g : Signal ι}


namespace Term

theorem eq (a : Term f) (b : Term g) : Rule (fun s t x => f s t x = g s t x) :=
  ⟨_,a.sub b,fun _ _ _ => sub_eq_zero⟩

theorem ne (a : Term f) (b : Term g) : Rule (fun s t x => f s t x ≠ g s t x) :=
  (a.eq b).deny

theorem le (a : Term f) (b : Term g) : Rule (fun s t x => f s t x ≤ g s t x) :=
  ((b.sub a).abs.eq (b.sub a)).congr fun _ _ _ => abs_eq_self.trans sub_nonneg

theorem lt (a : Term f) (b : Term g) : Rule (fun s t x => f s t x < g s t x) :=
  (b.le a).deny.congr fun _ _ _ => not_le

end Term

namespace Rule

lemma finite {P : κ → Test ι} (u : Finset κ) (a : ∀ i ∈ u, Rule (P i)) :
    Rule (fun s t x => ∀ i ∈ u, P i s t x) := by
  classical
  induction u using Finset.induction_on with
  | empty => exact (fixed True).congr fun _ _ _ => by simp
  | @insert j u h ih =>
    refine ((a j (Finset.mem_insert_self ..)).both (ih fun i b =>
      a i (Finset.mem_insert_of_mem b))).congr fun _ _ _ => ?_
    simp only [Finset.forall_mem_insert]

theorem all [Finite κ] {P : κ → Test ι} (a : ∀ i, Rule (P i)) :
    Rule (fun s t x => ∀ i, P i s t x) := by
  let _ := Fintype.ofFinite κ
  exact (finite Finset.univ fun i _ => a i).congr fun _ _ _ => by simp

end Rule

end
end Three.SampleTerm
