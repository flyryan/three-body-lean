import FastOriginTrace

/-! Free the offset variable and its moving observations first, then free the initial date and its state. -/
namespace Three.FastOrigin
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

/-- The exceptional set is countable even though the identities at different
origins may use completely unrelated real coefficients. -/
theorem fibre (H : Region m S) (u : m.Persists S) (j : Room S)
    (a : m.CartesianMotion I p v) (q : ∀ t ∈ I, (p t,v t) ∈ S)
    (r : equationsOf (Trace.arc I p v) = equationsOf S)
    (w : ∀ i, c i ≠ 0) (e : Function.Injective c)
    {G : ℝ → Snapshot → ℝ → Block n → ℝ}
    (left : ∀ t y, ∃ f : PoleTime.Law, ∀ s z, G s z t y = PoleTime.atTime s z f)
    (right : ∀ s z, ∃ f : Code n, ∀ t y, G s z t y = Sampled.point t y f)
    {A : Set ℝ} {B : ℝ → Set ℝ}
    (many : ¬A.Countable) (d : A ⊆ I) (wide : ∀ s ∈ A, ¬(B s).Countable)
    (slots : ∀ s ∈ A, B s ⊆ Sampled.times I s c)
    (law : ∀ s ∈ A, ∀ t ∈ B s, G s (p s,v s) t (Sampled.readings p v s c t) = 0) :
    ∀ s z, z ∈ S → ∀ t y, On S y → G s z t y = 0 := by
  let D := {s ∈ I | ¬ Complete m S c (p s,v s)}
  have small : D.Countable := except H u j a q r w e
  have big : ¬(A \ D).Countable := by
    intro h
    apply many
    apply Set.Countable.mono _ (h.union small)
    intro s k
    by_cases l : s ∈ D
    · exact Or.inr l
    exact Or.inl ⟨k,l⟩
  have arcs : Trace.arc I p v ⊆ S := by
    rintro _ ⟨s,g,rfl⟩
    exact q s g
  have k := (PoleTime.explicit a arcs H.valid H.clock).mpr r
  intro s z g t y i
  obtain ⟨f,hf⟩ := left t y
  rw [hf]
  refine first a k big (sdiff_subset.trans d) f ?_ s z g
  intro s l
  have h : Complete m S c (p s,v s) := by
    by_contra b
    exact l.2 ⟨d l.1,b⟩
  obtain ⟨f₁,h₁⟩ := right s (p s,v s)
  rw [←hf,h₁]
  refine h a (d l.1) rfl f₁ ?_ t y i
  apply times a s c (wide s l.1) (slots s l.1)
  intro t b
  exact (h₁ _ _).symm.trans (law s l.1 t b)

end
end Three.FastOrigin
