import LevelRatioZero

/-! No nonconstant rational function of the physical variables has zero derivative on a nonzero angular level. -/
namespace Three.LevelRatio
noncomputable section
open RealPhase RealPhase.Data Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {f g : Phase} {r : Snapshot}


theorem outside (v : g ∉ equationsOf (m.shell h ℓ)) :
    ∃ r ∈ m.shell h ℓ, observe (relative r) g ≠ 0 := by
  by_contra! a
  exact v (fun _ ⟨r,u,e⟩ => e ▸ a r u)

theorem constant (l : ℓ ≠ 0) (v : g ∉ equationsOf (m.shell h ℓ))
    (a : bracket m g f ∈ equationsOf (m.shell h ℓ)) :
    ∃ c : ℝ, f - sc c * g ∈ equationsOf (m.shell h ℓ) := by
  obtain ⟨r,w,j⟩ := outside v
  refine ⟨observe (relative r) f / observe (relative r) g,zero l ?_ w j ?_⟩
  · rwa [subtract]
  rw [map_sub,map_mul,read_scalar w.1,div_mul_cancel₀ _ j,sub_self]

theorem equivalent (l : ℓ ≠ 0) (v : g ∉ equationsOf (m.shell h ℓ)) :
    bracket m g f ∈ equationsOf (m.shell h ℓ) ↔
      ∃ c : ℝ, f - sc c * g ∈ equationsOf (m.shell h ℓ) := by
  refine ⟨constant l v,?_⟩
  rintro ⟨c,b⟩
  rw [←subtract m g f c]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (joint_invariant (m.shell_minimal h ℓ) _ b))
    (Ideal.mul_mem_left _ _ b)

end
end Three.LevelRatio
