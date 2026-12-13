module

public import ThreeBody.NewtonDrop

/-! # The witnesses follow the unique ordinary Newtonian motion -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Release

theorem unique_regular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → X} {f g : ℝ → X} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (F (g t)) t)
    (sf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (f t))
    (sg : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (g t))
    (he : f a = g a) : EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  let S := f '' Icc a b ∪ g '' Icc a b
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  have hl : LocallyLipschitzOn S F := by
    intro p hp
    have hh : ContDiffAt ℝ 1 F p := by
      rcases hp with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · exact sf t ht
      exact sg t ht
    obtain ⟨K,U,hu,hK⟩ := hh.exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hu,hK⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S)
    (fun _ _ => hK) cf (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩)
    cg (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T : ℝ} {q v r w : ℝ → Bodies E}

theorem Drop.unique (H : Drop M T q v) (G : Drop M T r w) (he : q 0 = r 0) :
    EqOn q r (Icc 0 T) ∧ EqOn v w (Icc 0 T) := by
  have hh := unique_regular (F := field M) (f := fun t => (q t,v t)) (g := fun t => (r t,w t))
    (a := 0) (b := T) (fun t ht => (H.speed t ht).prodMk (H.newton t ht))
    (fun t ht => (G.speed t ht).prodMk (G.newton t ht))
    (fun t ht => field_smooth M (H.rank t ht)) (fun t ht => field_smooth M (G.rank t ht))
    (by rw [H.rest,G.rest,he])
  exact ⟨fun _ ht => congrArg Prod.fst (hh ht),fun _ ht => congrArg Prod.snd (hh ht)⟩

end ThreeBody.Release
