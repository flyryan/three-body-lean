import PlanarRatesLow

/-! A single complete planar level forces saturation for a preserved prime family. -/
namespace Three.PlanarRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot} {S T : Set Snapshot} {f : R}


theorem of_sheet (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S)
    (a : compatible n ℓ) (t : slice m h ℓ n ⊆ S) :
    SpanSpace.saturated m h ℓ S := by
  rcases t.eq_or_ssubset with e|e
  · subst S
    exact fun _ j _ k w => ⟨k,w n j.2⟩
  exact low s p u c (larger_low a s p e)

theorem exists_sheet (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (g : SpanSpace.saturated m h ℓ S) : ∃ n : V ℝ, compatible n ℓ ∧ slice m h ℓ n ⊆ S := by
  by_cases b : ℓ = 0
  · subst ℓ
    obtain ⟨r,j,a⟩ := SpanSpace.triangle s p g
    exact ⟨area r,⟨a,cross_zero _⟩,fun t v => g r j t v.1 (SpanSpace.reduce a v.2)⟩
  obtain ⟨r,k⟩ := has_snapshot ((same_prime s).mp p)
  exact ⟨ℓ,⟨b,cross_self _⟩,fun t v => g r k t v.1 (SpanSpace.under_planar b (s k) v.2)⟩

theorem equivalent (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S) :
    (cartEquations S).height = (positionEquations S).height + 4 ↔
      ∃ n : V ℝ, compatible n ℓ ∧ slice m h ℓ n ⊆ S :=
  ⟨fun k => exists_sheet s p ((SpanSpace.classify s p c).mp ⟨u,k⟩),
   fun ⟨_,a,t⟩ => (SpanSpace.sufficient s p (of_sheet s p u c a t)).2⟩

end
end Three.PlanarRates
