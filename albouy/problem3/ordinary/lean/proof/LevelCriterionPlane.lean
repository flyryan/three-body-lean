import LevelCriterionHull

/-! No successful arc passes through a planar state. Planar failures occur on every nonzero angular level. -/
namespace Three.LevelCriterion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame EveryLevel LevelChart
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


theorem spanning (a : m.CartesianMotion I Q V₀) (j : s ∈ I)
    (b : Physical m h ℓ (Q s,V₀ s)) {t : ℝ} (u : t ∈ I)
    {z : V ℝ} (d : inPlane z (Q t,V₀ t)) : z = 0 := by
  by_contra k
  have y : onePlane (Trace.arc I Q V₀) := by
    refine ⟨z,k,?_⟩
    rintro _ ⟨v,g,rfl⟩
    have f := (plane_zero (Trace.valid a _ (Trace.holds u)) z).mp d
    exact (plane_zero (Trace.valid a _ (Trace.holds g)) z).mpr
      (propagation (plane_stable m z) a.project u g f)
  have c := fixed_lower (Trace.at_level a j) (Trace.arc_prime a j) y
  rw [(height a j b.1).mp b] at c
  norm_num at c

theorem fails (l : ℓ ≠ 0) (t : r ∈ planar m h ℓ) : ¬Physical m h ℓ r := by
  intro p
  obtain ⟨I,Q,V,j,e,a⟩ := p.2.1
  have b : Physical m h ℓ (Q 0,V 0) := by rwa [e]
  exact l (spanning a j b j (by rw [e]; exact t.2))

theorem both (m : Data) (h : ℝ) (l : ℓ ≠ 0) :
    (∃ r, Physical m h ℓ r) ∧
    (∃ t ∈ m.shell h ℓ, inPlane ℓ t ∧ ¬Physical m h ℓ t) := by
  obtain ⟨t,g⟩ := (planar_real m h l).2.1
  exact ⟨prescribe m h l,t,g.1,g.2,fails l g⟩

end
end Three.LevelCriterion
