import FastOriginLists

/-! Analytic identities extend from uncountably many dates. No openness or measurability of the dates is needed. -/
namespace Three.FastOrigin
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

theorem zeros {f : ℝ → ℝ} (a : AnalyticOnNhd ℝ f I) (g : IsPreconnected I)
    (p : ¬∀ t ∈ I, f t = 0) :
    {t ∈ I | f t = 0}.Countable := by
  have b : IsDiscrete {t ∈ I | f t = 0} := by
    apply isDiscrete_iff_nhdsNE.mpr
    intro t j
    apply inf_principal_eq_bot.mpr
    by_contra e
    apply p
    have u : ∃ᶠ v in 𝓝[≠] t, f v = 0 := by
      intro l
      apply e
      exact l.mono fun s h (q : s ∈ {v ∈ I | f v = 0}) => h q.2
    exact a.eqOn_of_preconnected_of_frequently_eq (g:=fun _ => 0)
      analyticOnNhd_const g j.1 u
  let := isDiscrete_iff_discreteTopology.mp b
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

theorem times {A : Set ℝ} (a : m.CartesianMotion I p v)
    (s : ℝ) (c : Fin n → ℝ) (h : ¬A.Countable) (k : A ⊆ Sampled.times I s c)
    (d : ∀ t ∈ A, Sampled.watch p v s c t F = 0) :
    ∀ t ∈ Sampled.times I s c, Sampled.watch p v s c t F = 0 := by
  by_contra e
  apply h
  apply Set.Countable.mono _ (zeros (FastAnalytic.trace a s c F) (Sampled.times_interval a.interval) e)
  intro t j
  exact ⟨k j,d t j⟩

theorem first {A : Set ℝ} (a : m.CartesianMotion I p v)
    (l : PoleTime.Determines I p v S) (h : ¬A.Countable) (k : A ⊆ I)
    (f : PoleTime.Law) (d : ∀ s ∈ A, PoleTime.atTime s (p s,v s) f = 0) :
    ∀ s : ℝ, ∀ z ∈ S, PoleTime.atTime s z f = 0 := by
  apply (l f).mp
  have g : AnalyticOnNhd ℝ (fun s => PoleTime.atTime s (p s,v s) f) I := by
    let c : Fin 1 → ℝ := fun _ => 1
    have u := FastAnalytic.trace a 0 c f
    have d : Sampled.times I 0 c = I := by
      ext t
      change (∀ i, (0:ℝ) + c i * t ∈ I) ↔ t ∈ I
      simp [c]
    rw [d] at u
    have e : Sampled.readings p v 0 c = (fun s _ => (p s,v s)) := by
      funext s i
      simp [Sampled.readings,c]
    unfold Sampled.watch at u
    rw [e] at u
    exact u
  by_contra e
  apply h
  apply Set.Countable.mono _ (zeros g a.interval e)
  intro t j
  exact ⟨k j,d t j⟩

end
end Three.FastOrigin
