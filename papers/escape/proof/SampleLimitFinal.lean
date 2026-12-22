import SampleLimitPositive

/-! One nonzero bivariate polynomial works for an arbitrary set of clock values. -/
namespace Three.SampleLimit
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


abbrev Equation (ι : Type) := MvPolynomial ι (Polynomial (Polynomial ℝ))

def atClock (s : ℝ) := read (RingHom.id ℝ) s

theorem graph (f z : Equation ι) (s : Set ℝ) (Y : ℝ → ℝ)
    (h : ∀ t ∈ s, approaches (atClock t) f z (Y t)) :
    ∃ q : Polynomial (Polynomial ℝ), q ≠ 0 ∧
      ∀ t ∈ s, read (atClock t) (Y t) q = 0 := by
  obtain ⟨q,e,w⟩ := positive f z
  exact ⟨q,e,fun t g => w _ _ (h t g)⟩

theorem late (f z : Equation ι) (Y : ℝ → ℝ)
    (h : ∀ᶠ t in atTop, approaches (atClock t) f z (Y t)) :
    ∃ q : Polynomial (Polynomial ℝ), q ≠ 0 ∧
      ∀ᶠ t in atTop, read (atClock t) (Y t) q = 0 := by
  obtain ⟨q,e,w⟩ := positive f z
  exact ⟨q,e,h.mono fun _ g => w _ _ g⟩

end
end Three.SampleLimit
