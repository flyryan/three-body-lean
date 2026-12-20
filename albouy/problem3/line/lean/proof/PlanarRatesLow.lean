import PlanarRatesSaturated

/-! Every preserved prime family of height at most five is saturated. -/
namespace Three.PlanarRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot} {S T : Set Snapshot} {f : R}


theorem low (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S) (k : (cartEquations S).height ≤ 5) :
    SpanSpace.saturated m h ℓ S := by
  have t := six_triangle s p (k.trans (by norm_num)) u
  apply (SpanSpace.classify s p c).mp
  refine ⟨u,?_⟩
  rcases rate_trichotomy s p u t with ⟨z,_⟩|⟨z,b,_⟩|⟨z,_⟩
  · exact z
  · rw [z] at k
    have w := (add_le_add_left b 5).trans k
    norm_num at w
  rw [z] at k
  have w : (6:ℕ∞) ≤ 5 := le_add_self.trans k
  norm_num at w

theorem larger_low (a : compatible n ℓ) (s : S ⊆ m.shell h ℓ)
    (p : (cartEquations S).IsPrime) (j : slice m h ℓ n ⊂ S) :
    (cartEquations S).height ≤ 5 := by
  obtain ⟨_,c,b,t,_⟩ := PlaneGap.properties m h a
  have w : cartEquations S < cartEquations (slice m h ℓ n) := by
    apply lt_of_le_not_ge (fun _ x _ y => x _ (j.1 y))
    intro e
    apply j.2
    obtain ⟨d,g,hg⟩ := c
    intro r k
    refine (hg r (s k).1).mpr ⟨(s k).2.1,fun i => ?_⟩
    have z : g i ∈ cartEquations (slice m h ℓ n) :=
      fun _ v => ((hg _ v.1.1).mp v).2 i
    exact (e z) r k
  have v := Ideal.height_add_one_le_of_lt_of_isPrime w
  rw [t,show (6:ℕ∞) = 5+1 by norm_num] at v
  exact (ENat.add_le_add_iff_right (by simp)).mp v

end
end Three.PlanarRates
