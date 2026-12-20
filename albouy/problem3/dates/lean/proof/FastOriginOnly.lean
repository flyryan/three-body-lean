import FastOriginShift

/-! A single observation recovers the original test. Repeated slots force additional equations. -/
namespace Three.FastOrigin
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

theorem reflects (a : m.CartesianMotion I p v)
    (e : ∀ z ∈ S, m.Valid z) (q : ∀ t ∈ I, (p t,v t) ∈ S)
    (d : Windows I p v S b) :
    equationsOf (Trace.arc I p v) = equationsOf S := by
  refine le_antisymm ?_ ?_
  · intro f k
    rintro _ ⟨r,w,rfl⟩
    have y : Vanishes S (Sampled.lift (0 : Fin (n+1)) f) := by
      apply drop d
      intro s t j
      rw [FastGrid.block _ 0 ((sample a q s b).valid t j 0)]
      exact (Trace.on_arc.mp k) _ (j 0)
    have g := y (fun _ => r) (fun _ => w)
    rwa [FastGrid.block _ 0 (e r w)] at g
  intro f k
  rw [Trace.on_arc]
  exact fun t j => k _ ⟨_,q t j,rfl⟩

theorem repeats (a : m.CartesianMotion I p v)
    (e : ∀ z ∈ S, m.Valid z) (q : ∀ t ∈ I, (p t,v t) ∈ S)
    (w : FastCatalog.Wide S) (d : Windows I p v S b) :
    Function.Injective b := by
  intro i j t
  by_contra l
  obtain ⟨f,u,g,r,k,x⟩ := w
  have z : Vanishes S (Sampled.lift i f - Sampled.lift j f) := by
    apply drop d
    intro s q₀ h
    have m₀ := (sample a q s b).valid q₀ h
    rw [map_sub,FastGrid.block _ _ (m₀ i),FastGrid.block _ _ (m₀ j)]
    simp [Sampled.readings,t]
  let y := fun l => if l=i then u else r
  have h : On S y := fun l => by dsimp [y];split <;> assumption
  have y₀ := z y h
  rw [map_sub,FastGrid.block _ _ (e _ (h i)),FastGrid.block _ _ (e _ (h j)),sub_eq_zero] at y₀
  exact x (by simpa [y,Ne.symm l] using y₀)

end
end Three.FastOrigin
