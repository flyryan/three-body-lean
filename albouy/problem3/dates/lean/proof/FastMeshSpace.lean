import FastMeshUniform

/-! Finite-dimensional interpolation on an arbitrary sufficiently fine grid. -/
namespace Three.FastMesh
noncomputable section
open Filter Topology RealPhase Set
variable {a b : ℝ} {S : Set ℝ}
variable {M : Submodule ℝ (ℝ → ℝ)}


/-- Evaluation on an arbitrary sufficiently close mesh is injective on the
space of restrictions of a finite family of continuous functions. -/
theorem space (k : M.FG) (h : ∀ f ∈ M, ContinuousOn f (Ioo a b)) :
    ∃ d : ℝ, 0 < d ∧ ∀ S, S ⊆ Ioo a b → Hits a b d S →
      ∀ f ∈ M, (∀ t ∈ S, f t = 0) → ∀ t ∈ Ioo a b, f t = 0 := by
  let _ : FiniteDimensional ℝ M := (Submodule.fg_iff_finiteDimensional _).mp k
  let D := Fin (Module.finrank ℝ M)
  let B := Module.finBasis ℝ M
  let L : (D → ℝ) →ₗ[ℝ] (ℝ → ℝ) := M.subtype.comp B.equivFun.symm.toLinearMap
  have form (x : D → ℝ) (t : ℝ) : L x t = ∑ i, x i * (B i).val t := by
    change ((B.equivFun.symm x : M) : ℝ → ℝ) t = _
    rw [B.equivFun_symm_apply]
    simp [Finset.sum_apply]
    rfl
  have c (x : D → ℝ) (t : ℝ) (j : t ∈ Ioo a b) :
      ContinuousAt (fun u : (D → ℝ) × ℝ => L u.1 u.2) (x,t) := by
    simp only [form]
    exact tendsto_finsetSum _ fun i _ =>
      (((continuous_apply i).continuousAt.comp continuousAt_fst).mul
        (((h _ (B i).2).continuousAt (isOpen_Ioo.mem_nhds j)).comp continuousAt_snd)).tendsto
  obtain ⟨d,p,q⟩ := uniform L c
  refine ⟨d,p,?_⟩
  intro S s m f g e
  have u : L (B.equivFun ⟨f,g⟩) = f := by
    change ((B.equivFun.symm (B.equivFun ⟨f,g⟩) : M) : ℝ → ℝ) = f
    rw [B.equivFun.symm_apply_apply]
  rw [←u] at e ⊢
  exact q S s m _ e

end
end Three.FastMesh
