import FastMeshTest

/-! Removing the coefficient directions vanishing on the interval. -/
namespace Three.FastMesh
noncomputable section
open Filter Topology RealPhase Set


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {a b : ℝ}

def silent (L : E →ₗ[ℝ] (ℝ → ℝ)) (a b : ℝ) : Submodule ℝ E where
  carrier := {x | ∀ t ∈ Ioo a b, L x t = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y p q t i
    simp only [map_add,Pi.add_apply,p t i,q t i,zero_add]
  smul_mem' := by
    intro r x p t i
    simp only [map_smul,Pi.smul_apply,p t i,smul_zero]

theorem uniform (L : E →ₗ[ℝ] (ℝ → ℝ))
    (c : ∀ x t, t ∈ Ioo a b → ContinuousAt (fun u : E × ℝ => L u.1 u.2) (x,t)) :
    ∃ d : ℝ, 0 < d ∧ ∀ S, S ⊆ Ioo a b → Hits a b d S →
       ∀ x, (∀ t ∈ S, L x t = 0) → ∀ t ∈ Ioo a b, L x t = 0 := by
  obtain ⟨W,h⟩ := (silent L a b).exists_isCompl
  let K := Metric.sphere (0:E) 1 ∩ (W : Set E)
  have k : IsCompact K :=
    (isCompact_sphere (0:E) 1).inter_right W.isClosed_of_finiteDimensional
  have nz : ∀ x ∈ K, ∃ t ∈ Ioo a b,
      L x t ≠ 0 ∧ ContinuousAt (fun v : E × ℝ => L v.1 v.2) (x,t) := by
    intro x j
    have n : x ∉ silent L a b := by
      intro e
      have q := Submodule.disjoint_def.mp h.disjoint _ e j.2
      have w := Metric.mem_sphere.mp j.1
      simp [q] at w
    change ¬∀ t ∈ Ioo a b, L x t = 0 at n
    push Not at n
    obtain ⟨t,i,u⟩ := n
    exact ⟨t,i,u,c _ _ i⟩
  obtain ⟨d,p,w⟩ := test (f:=fun x => L x) k nz
  refine ⟨d,p,?_⟩
  intro S s m x y
  obtain ⟨u,i,v,j,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ silent L a b ⊔ W by rw [h.sup_eq_top];trivial)
  by_cases z : v = 0
  · rw [z,add_zero]
    exact i
  have t : ‖v‖⁻¹ • v ∈ K := by
    refine ⟨?_,W.smul_mem _ j⟩
    simp [norm_smul,norm_ne_zero_iff.mpr z]
  obtain ⟨r,g,b⟩ := w S m _ t
  have e := y r g
  rw [map_add,Pi.add_apply,i r (s g),zero_add] at e
  exact (b (by rw [map_smul,Pi.smul_apply,e,smul_zero])).elim

end
end Three.FastMesh
