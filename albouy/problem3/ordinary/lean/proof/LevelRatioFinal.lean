import LevelRatioMotion

/-! Every rational first integral at fixed energy and nonzero angular momentum is constant on its domain. -/
namespace Three.LevelRatio
noncomputable section
open RealPhase RealPhase.Data Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {f g : Phase} {r : Snapshot}


theorem numerator (v : g ∉ equationsOf (m.shell h ℓ)) (a : along m h ℓ g f) :
    bracket m g f ∈ equationsOf (m.shell h ℓ) := by
  have k : g * bracket m g f ∈ equationsOf (m.shell h ℓ) := by
    rintro _ ⟨r,u,rfl⟩
    rw [map_mul]
    by_cases y : observe (relative r) g = 0
    · rw [y,zero_mul]
    rw [derive a u y,mul_zero]
  exact ((m.shell_minimal h ℓ).1.1.mem_or_mem k).resolve_left v

theorem no_integral (l : ℓ ≠ 0) (v : g ∉ equationsOf (m.shell h ℓ))
    (a : along m h ℓ g f) :
    ∃ c : ℝ, ∀ r ∈ m.shell h ℓ, observe (relative r) f = c * observe (relative r) g := by
  obtain ⟨c,w⟩ := constant l v (numerator v a)
  refine ⟨c,?_⟩
  intro r u
  have z := w _ ⟨r,u,rfl⟩
  rw [map_sub,map_mul,read_scalar u.1,sub_eq_zero] at z
  exact z

theorem same_value (l : ℓ ≠ 0) (a : along m h ℓ g f)
    (u : r ∈ m.shell h ℓ) (j : observe (relative r) g ≠ 0)
    {z : Snapshot} (q : z ∈ m.shell h ℓ) (b : observe (relative z) g ≠ 0) :
    observe (relative r) f / observe (relative r) g =
    observe (relative z) f / observe (relative z) g := by
  obtain ⟨c,k⟩ := no_integral l (fun i => j (i _ ⟨_,u,rfl⟩)) a
  rw [k r u,k z q,mul_div_cancel_right₀ _ j,mul_div_cancel_right₀ _ b]

end
end Three.LevelRatio
