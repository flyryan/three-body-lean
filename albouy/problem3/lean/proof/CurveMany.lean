import CurveCrossing

/-! An irreducible homogeneous plane equation gives a prime family exactly when it takes both signs. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


lemma misses {x z u : V ℝ} (v : off x z W) (i : u∈W) (b : u≠0) (k : a≠0) :
    u ×₃ step x z a≠0 := by
  intro e
  obtain ⟨c,j⟩ := tilt_real b e
  obtain ⟨p,r,s,t⟩ := v u i
  have y := congrArg (fun q => p ⋆₃ q) j
  change p ⋆₃ step x z a=p ⋆₃ (c • u) at y
  rw [step,dot_add,dot_mul,dot_mul,dot_mul,r,s,mul_zero,mul_zero,zero_add] at y
  exact mul_ne_zero k t y

theorem many_of_changes (g : changes F) : many F := by
  classical
  rintro W f b
  obtain ⟨⟨x,i⟩,⟨y,j⟩⟩ := g
  obtain ⟨z,d,e⟩ := choice x y (f.insert up)
  have q : ∃ u : V ℝ, off u z (insert up W) ∧ ∃ t : ℝ, t≠0 ∧ eval (step u z t) F=0 := by
    rcases le_total 0 (eval z F) with k|k
    · exact ⟨x,d,root (Or.inl ⟨i,k⟩)⟩
    exact ⟨y,e,root (Or.inr ⟨j,k⟩)⟩
  obtain ⟨u,v,t,k,r⟩ := q
  refine ⟨_,?_,r,fun n a => misses v (Set.mem_insert_of_mem _ a) (b n a) k⟩
  have h : up≠0 := fun eq => one_ne_zero (congrFun eq 2)
  intro l
  apply misses v (Set.mem_insert up W) h k
  rw [l]
  simp [cross]

end
end Three.Curve
