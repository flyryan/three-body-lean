import ScaleRayPivot

/-! The finite set of exceptional scales for a finite list of columns. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
variable {ι : Type} [Fintype ι] {R : ℕ → ℝ → ι → ℝ}


theorem finite_support (s : Finset ι) (h : ∀ n i, Regular (fun x => R n x i))
    (j : ∀ n x, 0 < x → ∀ i, i ∉ s → R n x i = 0) :
    {t : ℝ | 0 < t ∧ ¬ Lifts R t}.Finite := by
  classical
  induction s using Finset.strongInductionOn generalizing R with
  | _ s ih =>
    by_cases g : ∀ n x, 0 < x → ∀ i, R n x i = 0
    · apply Set.finite_empty.subset
      exact fun t v => False.elim (v.2 (.zero g t))
    push Not at g
    obtain ⟨p,a,ha,i,hi⟩ := g
    have u : i ∈ s := by
      by_contra w
      exact hi (j p a ha i w)
    have k := h p i
    have z (n) (x : ℝ) (hx : 0 < x) (r : ι) (e : r ∉ s.erase i) :
        eliminate R p i n x r = 0 := by
      by_cases b : r = i
      · subst r
        exact eliminate_zero _ _ _ _ _
      have nmem : r ∉ s := fun l => e (Finset.mem_erase.mpr ⟨b,l⟩)
      simp only [eliminate, Pi.sub_apply, Pi.smul_apply,j n x hx r nmem,
        j p x hx r nmem, smul_zero, sub_self]
    have f := ih _ (Finset.erase_ssubset u) (regularEntry h p i) z
    apply (f.union (k.roots ⟨a,ha,hi⟩)).subset
    rintro t ⟨b,d⟩
    by_cases e : R p t i = 0
    · exact Or.inr ⟨b,e⟩
    exact Or.inl ⟨b,fun y => d (y.back h e)⟩

/-- Only finitely many positive scales can acquire new linear relations
that do not come from rationally varying ones, even for infinitely many rows. -/
theorem finite (h : ∀ n i, Regular (fun x => R n x i)) :
    {t : ℝ | 0 < t ∧ ¬ Lifts R t}.Finite :=
  finite_support Finset.univ h (by simp)

end
end Three.ScaleRay
