import JetPathContinue

/-! Transfer between different paths and different intervals through common derivative data. -/
namespace Three.JetPath
noncomputable section
open Set Filter Topology
variable {A : Type} [CommRing A] {D : A → A} {f : A} {n : ℕ} {I : Set ℝ} {s t : ℝ} {z : ℝ → A →+* ℝ}

theorem transfer [IsNoetherianRing A] {w : ℝ → A →+* ℝ} {J : Set ℝ} {u : ℝ}
    (a : follows D I z) (o : IsOpen I) (s₀ : s∈I)
    (b : follows D J w) (p : IsOpen J) (c : IsPreconnected J) (u₀ : u∈J)
    (e : z s=w u) (g : ∀ᶠ r in 𝓝 s, z r f=0) :
    ∀ r∈J, w r f=0 := by
  have j := derivatives a s₀ o g
  rw [e] at j
  exact fun _ i => propagate b p c u₀ i j

theorem flat_iff [IsNoetherianRing A] (a : follows D I z) (o : IsOpen I)
    (c : IsPreconnected I) (s₀ : s∈I) :
    flat D f (z s) ↔ ∀ t∈I, z t f=0 := by
  refine ⟨fun e _ t₀ => propagate a o c s₀ t₀ e,fun e => ?_⟩
  exact derivatives a s₀ o ((o.eventually_mem s₀).mono e)

theorem germ [IsNoetherianRing A] (a : follows D I z) (o : IsOpen I)
    (c : IsPreconnected I) (s₀ : s∈I) :
    (∀ᶠ r in 𝓝 s, z r f=0) ↔ ∀ t∈I, z t f=0 := by
  exact ⟨fun g => (flat_iff a o c s₀).mp (derivatives a s₀ o g),
    fun e => (o.eventually_mem s₀).mono e⟩

end
end Three.JetPath
