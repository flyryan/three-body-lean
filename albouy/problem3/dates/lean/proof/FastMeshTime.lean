import FastMeshRigid

/-! Finite spans for differences whose quotient has a common increment. -/
namespace Three.FastMesh
noncomputable section
open Filter Topology RealPhase Set
variable {a b : ℝ} {S : Set ℝ}
variable {M : Submodule ℝ (ℝ → ℝ)}


/-- Adjoin time times every function in the original finite span. -/
def tick : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f t := t * f t
  map_add' f g := by ext t; simp [mul_add]
  map_smul' r f := by ext t; simp [mul_left_comm]

def enlarged (M : Submodule ℝ (ℝ → ℝ)) := M ⊔ M.map tick

theorem enlarged_fg (k : M.FG) : (enlarged M).FG := k.sup (k.map tick)

theorem enlarged_con (c : ∀ f ∈ M, ContinuousOn f S) :
    ∀ f ∈ enlarged M, ContinuousOn f S := by
  intro f i
  obtain ⟨g,gj,_,⟨h,hj,rfl⟩,rfl⟩ := Submodule.mem_sup.mp i
  exact (c g gj).add (continuousOn_id.mul (c h hj))

theorem drift {f g : ℝ → ℝ} (u : f ∈ M) (v : g ∈ M) (w : ℝ) :
    (fun t => f t - w*t*g t) ∈ enlarged M := by
  have k : f - w • tick g ∈ enlarged M := by
    apply Submodule.sub_mem
    · exact (le_sup_left : M ≤ enlarged M) u
    · apply Submodule.smul_mem
      exact (le_sup_right : M.map tick ≤ enlarged M) ⟨g,v,rfl⟩
  convert k using 1
  ext t
  simp [tick,mul_assoc]

end
end Three.FastMesh
