import FreedomFinite

/-! Without any position equation, only two outcomes can remain.
Either the family satisfies exactly the polynomial identities of the
whole joint level, or all six rates admit separate polynomial equations. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction
variable {S : Set Snapshot} {m : Data} {h : ℝ} {ℓ : V ℝ}

lemma no_positions : ¬positionRelation S ↔ positionEquations S=⊥ := by
  constructor
  · intro k
    by_contra b
    obtain ⟨f,t,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
    exact k ⟨f,n,t⟩
  rintro e ⟨f,n,j⟩
  exact n (Ideal.mem_bot.mp (e ▸ (show f∈positionEquations S from j)))

theorem unrestricted_dichotomy (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (j : ¬positionRelation S) :
    cartEquations S=cartEquations (m.shell h ℓ) ∨
    ((cartEquations S).height=6 ∧ algebraicRates S ∧ finiteRates S) := by
  by_cases g : cartEquations S≤cartEquations (m.shell h ℓ)
  · exact Or.inl (le_antisymm g (fun _ b _ i => b _ (s i)))
  right
  have a : 5≤(cartEquations S).height := extra_five s (by
    by_contra! z
    exact g fun f e => z f e)
  have b : 6≤(cartEquations S).height := by
    have d := lt_of_le_of_ne a (fun k => j (plane_position (fifth_necessary s p k.symm u).2.2))
    rw [show (6:ℕ∞)=5+1 by norm_num]
    exact (ENat.add_one_le_iff (by simp)).mpr d
  have f := Freedom.bound p
  have w := no_positions.mp j
  rw [w,Ideal.height_bot,zero_add] at f
  have y := le_antisymm f b
  have e := (rates_iff p).mp (by rw [w,Ideal.height_bot,zero_add,y])
  exact ⟨y,e,rates_finite s p e⟩

theorem unrestricted_algebraic (s : S ⊂ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S) (j : ¬positionRelation S) :
    (cartEquations S).height=6 ∧ algebraicRates S ∧ finiteRates S := by
  apply (unrestricted_dichotomy s.1 p u j).resolve_left
  intro e
  obtain ⟨f,g,k⟩ := extra_of_closed s c
  rw [e] at g
  exact k g

end
end Three.RealPhase.Data
