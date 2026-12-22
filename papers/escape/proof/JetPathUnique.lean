import JetPathBound

/-! Local uniqueness propagates the zero vector along the whole interval. -/
namespace Three.JetPath
noncomputable section
open Set Filter Topology
variable {A : Type} [CommRing A] {D : A → A} {f : A} {n : ℕ} {I : Set ℝ} {s t : ℝ} {z : ℝ → A →+* ℝ}

lemma zero {a : Mat n} : act a 0=0 := by
  funext i
  simp [act]

lemma unique {b : ℝ → Mat n} {v : ℝ → Vec n}
    (u : ∀ r∈I, ContinuousAt b r)
    (w : ∀ r∈I, HasDerivAt v (act (b r) (v r)) r)
    (o : IsOpen I) (c : IsPreconnected I) (a : s∈I) (d : t∈I) (e : v s=0) :
    v t=0 := by
  have local_step (r) (p : r∈I) :
      ∀ᶠ j in 𝓝[I] r, (v r=0 ↔ v j=0) := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases j : v r=0
    · obtain ⟨K,jk⟩ := bound (u r p)
      have l : ∀ᶠ t in 𝓝 r, t∈I := o.mem_nhds p
      have z : (v =ᶠ[𝓝 r] fun _ => (0:Vec n)) :=
        ODE_solution_unique_of_eventually (v:=fun t => act (b t)) (s:=fun _ => univ)
          jk (l.mono (fun t k => ⟨w t k,mem_univ _⟩))
          (Eventually.of_forall (fun t => ⟨by rw [zero]; exact hasDerivAt_const t _,mem_univ _⟩)) j
      exact z.mono (fun _ y => iff_of_true j y)
    · have l := (w r p).continuousAt.eventually_ne j
      exact l.mono (fun _ y => iff_of_false j y)
  exact (c.induction₂ (fun i j => v i=0 ↔ v j=0) local_step
    (fun _ _ _ _ _ _ x y => x.trans y) (fun _ _ _ _ x => x.symm) a d).mp e

end
end Three.JetPath
