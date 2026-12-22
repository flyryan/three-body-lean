import SampleTermWitness

/-! Pair two descriptions without requiring uniqueness of their auxiliary variables. -/
namespace Three.SampleTerm
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit
variable {ι κ ν : Type}


variable {f g : Signal ι}

theorem pair (a : Term f) (b : Term g) :
    ∃ (κ : Type) (_ : Fintype κ) (p z u : Equation (ι ⊕ κ)), Models f p z ∧ Models g p u := by
  obtain ⟨K,h,p,z,y⟩ := a
  obtain ⟨N,k,q,u,v⟩ := b
  let j : K → K ⊕ N := Sum.inl
  let l : N → K ⊕ N := Sum.inr
  let c := (lift j p)^2 + (lift l q)^2
  have eqn (s t : ℝ) (x : ι → ℝ) (w : K ⊕ N → ℝ) :
      val s t (Sum.elim x w) c = 0 ↔
        val s t (Sum.elim x (w ∘ j)) p = 0 ∧ val s t (Sum.elim x (w ∘ l)) q = 0 := by
    dsimp only [c]
    rw [map_add,map_pow,map_pow,project,project,sqs]
  have fea (s t : ℝ) (x : ι → ℝ) : ∃ w, val s t (Sum.elim x w) c = 0 := by
    obtain ⟨r,d⟩ := y.feasible s t x
    obtain ⟨a,e⟩ := v.feasible s t x
    exact ⟨Sum.elim r a,(eqn ..).mpr ⟨d,e⟩⟩
  refine ⟨K ⊕ N,inferInstance,c,lift j z,lift l u,⟨fea,?_⟩,⟨fea,?_⟩⟩
  · intro s t x w e
    rw [project]
    exact y.sound ((eqn ..).mp e).1
  intro s t x w e
  rw [project]
  exact v.sound ((eqn ..).mp e).2

end
end Three.SampleTerm
