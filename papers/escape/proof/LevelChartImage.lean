import LevelChartSpace

/-! A proper algebraic exception on the physical level projects into a proper algebraic exception in eight coordinates. -/
namespace Three.LevelChart
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {f : Phase} {r : Snapshot}


theorem small (a : S ⊆ m.shell h ℓ) (b : f ∈ equationsOf S)
    (v : f ∉ equationsOf (m.shell h ℓ)) :
    ∃ F : Test, F ≠ 0 ∧ ∀ x ∈ work S, observe x (params (full m) F) = 0 := by
  by_contra! p
  have u : levelSet m h ℓ ⊆ (equationsOf S : Set Phase) := Ideal.span_le.mp (level_below a)
  obtain ⟨B,k,t⟩ := bound a u (Set.Subset.refl _) (full_reads m h ℓ) p
  exact v (prime_on_shell k (t b))

theorem projected (v : f ∉ equationsOf (m.shell h ℓ)) :
    ∃ F : Test, F ≠ 0 ∧ ∀ w, eval w F ≠ 0 → ∀ r, lift m h ℓ w r →
      observe (relative r) f ≠ 0 := by
  let A := {r ∈ m.shell h ℓ | observe (relative r) f = 0}
  have a : A ⊆ m.shell h ℓ := fun _ y => y.1
  have b : f ∈ equationsOf A := by rintro _ ⟨z,u,rfl⟩; exact u.2
  obtain ⟨F,k,t⟩ := small a b v
  refine ⟨F,k,?_⟩
  rintro w y z ⟨j,i,l,o⟩ g
  have e : (observe (relative z)).comp (params (full m)) = eval w := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,params,eval₂Hom_C,read_scalar j.1,eval_C]
    · intro d
      rw [RingHom.comp_apply,params,eval₂Hom_X',eval_X,o d]
  apply y
  rw [←e]
  exact t _ ⟨⟨z,⟨j,g⟩,rfl⟩,i,l⟩

end
end Three.LevelChart
