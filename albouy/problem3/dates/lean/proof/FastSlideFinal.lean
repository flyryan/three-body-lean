import FastSlideBoundary

/-! Detection at the fast-pair limit, independent of the number of earlier dates. -/
namespace Three.FastSlide
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow FastTurn
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}
variable {A : PoleClock.Field E} {c u a d : ℝ} {z : ℝ × E}

variable {l r : ℝ}

/-- Regions admitting arbitrarily short limiting periods can test
    separation of two observations for any fixed analytic span. -/
theorem rigidity (p : M.FG) (w : ∀ v ∈ M, AnalyticOnNhd ℝ v (Ioo l r))
    (q : l < r) (z : NoAffine l r M) :
    ∃ e : ℝ, 0 < e ∧ ∀ (A : PoleClock.Field E) (c d : ℝ), c ≠ 0 →
      ∀ U : Set E, IsOpen U → U ⊆ A.O →
      (∀ y ∈ U, ∃ b : Lap A.O A.K y, |b.shift c b.period| < e) →
      ∀ f g, Row A.O M f → Row A.O M g →
      (∀ y ∈ U, Physical A c d (Ioo l r) f g y) →
      ∀ x ∈ U, ¬ Different (Ioo l r) x f g := by
  obtain ⟨e,he,s⟩ := FastTurn.limit (E:=E) p w q z
  refine ⟨e,he,?_⟩
  intro A c d n U o i b f g j k h x u y
  obtain ⟨v,v',a,a',m,t,H,K,h₁,h₂,p₁,p₂,⟨w',q',w₀⟩,sc⟩ :=
    FastRow.anchor j k y o i u
  have eq : ∀ᶠ z in 𝓝 ((0:ℝ),v), Match f g H K a m t z (Ioo l r) := sc
  have st := sliding (i v') eq (h _ v') isOpen_Ioo w k h₁ h₂
  obtain ⟨b₀,r₀⟩ := b _ v'
  exact w₀ (s b₀ n r₀ h₁ h₂ st a a' p₁ p₂ w' q')

end
end Three.FastSlide
