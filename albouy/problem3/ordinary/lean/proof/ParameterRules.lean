import PlaneObstruction

/-! Exact differential calculus for one transcendental parameter.
The variable derivative and coefficient derivatives are independent. -/
namespace Three.ZPlane
noncomputable section
open Polynomial

section Ring
variable {K : Type*} [CommRing K] {D : K → K}

def byCoeff (d : Law D) (p : K[X]) : K[X] :=
  AddMonoidAlgebra.map (show K →+ K from ⟨⟨D,d.zero⟩,d.add⟩) p

lemma byCoeff_at (d : Law D) (p : K[X]) (i : ℕ) :
    (byCoeff d p).coeff i=D (p.coeff i) := rfl
lemma byCoeff_law (d : Law D) : Law (byCoeff d) := by
  constructor
  · intro p q;ext n;simp only [byCoeff_at,coeff_add,d.add]
  · intro p q
    ext n
    have m {α : Type} (s : Finset α) (f : α → K) : D (∑ i∈s, f i)=∑ i∈s, D (f i) :=
      map_sum (show K →+ K from ⟨⟨D,d.zero⟩,d.add⟩) f s
    simp only [RingHom.id_apply,coeff_add,coeff_mul,byCoeff_at,m,prodD d,Finset.sum_add_distrib]
lemma byCoeff_C (d : Law D) (x) : byCoeff d (C x)=C (D x) := by
  ext n
  rw [byCoeff_at,coeff_C,coeff_C]
  split <;> simp [d.zero]
lemma byCoeff_X (d : Law D) : byCoeff d X=0 := by
  ext n
  rw [byCoeff_at,coeff_X,coeff_zero]
  split <;> simp [d.one,d.zero]

lemma var_law : Law (fun p : K[X] => derivative p) :=
  ⟨fun p q => map_add derivative p q,fun _ _ => derivative_mul⟩

end Ring

section Lift
variable {R K E : Type*} [CommRing R] [Field K] [Field E] [CharZero E]

lemma extend_rule {j : R →+* E} {D : R → E} (h : Function.Injective j) (d : Rule j D) :
    ∃ F, Law F ∧ ∀ x, F (j x)=D x := by
  let J := descend d fun x e => by rw [(map_eq_zero_iff j h).mp e,d.zero]
  obtain ⟨F,k,v⟩ := J.total
  exact ⟨F,k,fun x => v _ _ ⟨x,rfl,rfl⟩⟩

namespace Parameter
variable {φ : K[X] →+* E} (w : Parameter φ)
include w
lemma lift {D : K → K} (d : Law D) : ∃ F, Law F ∧ F (φ X)=0 ∧
    ∀ a, F (φ (C a))=φ (C (D a)) := by
  obtain ⟨F,f,e⟩ := extend_rule w.inj ((byCoeff_law d).post φ)
  refine ⟨F,f,?_,?_⟩
  · rw [e,Function.comp_apply,byCoeff_X,map_zero]
  · intro a; rw [e,Function.comp_apply,byCoeff_C]

lemma variable_deriv : ∃ F, Law F ∧ F (φ X)=1 ∧ ∀ a, F (φ (C a))=0 := by
  obtain ⟨F,f,e⟩ := extend_rule w.inj (var_law.post φ)
  refine ⟨F,f,?_,?_⟩
  · simpa using e X
  · intro a;simpa using e (C a)
end Parameter
end Lift
end
end Three.ZPlane
