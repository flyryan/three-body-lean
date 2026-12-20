import FastMeshMove

/-! For sufficiently short shifts only proportional functions can pass a two-date test. -/
namespace Three.FastMesh
noncomputable section
open Filter Topology RealPhase Set
variable {a b : ℝ} {S : Set ℝ}
variable {M : Submodule ℝ (ℝ → ℝ)}


/-- The untimed span has no representation of an affine function of nonzero
    slope as a ratio, with a denominator active on this interval. -/
def NoAffine (a b : ℝ) (M : Submodule ℝ (ℝ → ℝ)) :=
  ∀ f ∈ M, ∀ g ∈ M, Active a b g → ∀ w y : ℝ,
    (∀ t ∈ Ioo a b, f t = (w*t+y)*g t) → w = 0

theorem translation (k : M.FG) (c : ∀ f ∈ M, ContinuousOn f (Ioo a b))
    (y : a < b) (r : NoAffine a b M) :
    ∃ e : ℝ, 0 < e ∧ ∀ d, 0 < d → d < e →
      ∀ f ∈ M, ∀ g ∈ M, Active a b g → Together a b d f g →
        ∃ z : ℝ, ∀ t ∈ Ioo a b, f t = z * g t := by
  obtain ⟨e,h,u⟩ := small (enlarged_fg k) (enlarged_con c) y
  refine ⟨min e (b-a),lt_min h (sub_pos.mpr y),?_⟩
  intro d p q f v g t n j
  obtain ⟨j₁,j₂⟩ := lt_min_iff.mp q
  obtain ⟨w,i⟩ := j.affine n (c g t) p j₂
  obtain ⟨z,l⟩ := u d p j₁ _ (drift v t w) g ((le_sup_left : M ≤ enlarged M) t) n i
  have e' : ∀ s ∈ Ioo a b, f s = (w*s+z)*g s := by
    intro s si
    have d' := l s si
    linarith only [d']
  have m := r f v g t n w z e'
  exact ⟨z,by simpa [m] using e'⟩

end
end Three.FastMesh
