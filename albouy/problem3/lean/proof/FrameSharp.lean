import FrameDynamics

/-! The exact minimum algebraic codimension among all nonempty proper
preserved algebraic families on a physical joint level. -/
namespace Three.RealPhase.Data
noncomputable section
open Set
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

theorem extra_five (a : S ⊆ m.shell h ℓ)
    (extra : ∃ f∈cartEquations S, f∉cartEquations (m.shell h ℓ)) :
    5≤(cartEquations S).height := by
  have := (m.shell_real h ℓ).2.2.2.1
  have t : cartEquations (m.shell h ℓ)≤cartEquations S :=
    fun _ k _ e => k _ (a e)
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P p => ?_
  have := p.1.1
  obtain ⟨f,g,c⟩ := extra
  have b : cartEquations (m.shell h ℓ)<P :=
    lt_of_le_not_ge (t.trans p.1.2) (fun k => c (k (p.1.2 g)))
  have d := Ideal.height_add_one_le_of_lt_of_isPrime b
  rw [(m.shell_real h ℓ).2.2.2.2,show (4:ℕ∞)+1=5 by norm_num] at d
  exact d

lemma extra_of_closed (a : S ⊂ m.shell h ℓ) (g : m.algebraicOnEnergy h S) :
    ∃ f∈cartEquations S, f∉cartEquations (m.shell h ℓ) := by
  obtain ⟨n,f,e⟩ := g
  obtain ⟨r,k,w⟩ := Set.exists_of_ssubset a
  have b : ¬∀ i, MvPolynomial.eval (cartVars r) (f i)=0 :=
    fun z => w ((e r k.1).mpr ⟨k.2.1,z⟩)
  obtain ⟨i,u⟩ := not_forall.mp b
  exact ⟨f i,fun t v => ((e t (a.1 v).1).mp v).2 i,fun z => u (z r k)⟩

def properHeights (m : Data) (h : ℝ) (ℓ : V ℝ) : Set ℕ∞ :=
  {n | ∃ S : Set Snapshot, S ⊂ m.shell h ℓ ∧ S.Nonempty ∧ m.Persists S ∧
      m.algebraicOnEnergy h S ∧ (cartEquations S).height=n}

theorem first_at_zero (m : Data) (h : ℝ) : IsLeast (m.properHeights h 0) 5 := by
  constructor
  · obtain ⟨S,g⟩ := m.axis_branch h
    have u : S ⊆ m.shell h 0 := fun r k => ⟨g.valid r k,g.energy r k,g.angular r k⟩
    have t := (cartesian_count g.valid).trans g.height
    have w : S ⊂ m.shell h 0 := by
      refine ⟨u,fun b => ?_⟩
      rw [Set.Subset.antisymm u b,(m.shell_real h 0).2.2.2.2] at t
      norm_num at t
    exact ⟨S,w,has_snapshot g.component.1.1,g.persists,exact_on_energy g.valid g.energy g.exactSet,t⟩
  · rintro _ ⟨S,u,_,_,z,rfl⟩
    exact extra_five u.1 (extra_of_closed u z)

theorem first_at_nonzero (m : Data) (h : ℝ) (l : ℓ≠0) :
    IsLeast (m.properHeights h ℓ) 6 := by
  constructor
  · exact ⟨_,Frame.planar_real m h l⟩
  · rintro _ ⟨S,u,_,v,z,rfl⟩
    exact closed_six u l v z

theorem sharp_gap (m : Data) (h : ℝ) (ℓ : V ℝ) :
    (cartEquations (m.shell h ℓ)).IsPrime ∧ (cartEquations (m.shell h ℓ)).height=4 ∧
    (ℓ=0 → IsLeast (m.properHeights h ℓ) 5) ∧ (ℓ≠0 → IsLeast (m.properHeights h ℓ) 6) :=
  ⟨(m.shell_real h ℓ).2.2.2.1,(m.shell_real h ℓ).2.2.2.2,
   fun e => e.symm ▸ m.first_at_zero h,fun l => m.first_at_nonzero h l⟩

#print axioms extra_five
#print axioms sharp_gap
end
end Three.RealPhase.Data
