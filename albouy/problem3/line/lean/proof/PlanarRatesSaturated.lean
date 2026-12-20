import PlanarRatesOpen

/-! Saturation yields two independent rates off each proper position equation, also for varying planes. -/
namespace Three.PlanarRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot} {S T : Set Snapshot} {f : R}


lemma larger (i : T ⊆ S) (v : f ∉ positionEquations T) (u : wide m T) :
    ∃ q : Triple, eval q.pair f ≠ 0 ∧ roomAt m S q := by
  obtain ⟨q,e,z,d⟩ := u f v
  exact ⟨q,e,z,Filter.mem_of_superset d (Set.image_mono (fun _ k => i k))⟩

lemma point (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (y : ∃ r ∈ S, area r ≠ 0) (v : f ∉ positionEquations S) :
    ∃ r ∈ S, area r ≠ 0 ∧ eval r.1.pair f ≠ 0 := by
  obtain ⟨i,d⟩ := Freedom.tri s y
  rw [Tilt.proj_eq (m:=m) (fun _ t => (s t).1)] at v
  have a : normalXY i * embedQ f ∉ equationsOf S :=
    ((same_prime s).mp p).mul_notMem d v
  by_contra! e
  apply a
  rintro _ ⟨r,t,rfl⟩
  rw [map_mul,applyQ (s t).1]
  by_cases b : area r = 0
  · rw [show observe (relative r) (normalXY i) = area r i from
      congrFun (read_area (s t).1) i,b,Pi.zero_apply,zero_mul]
  rw [e r t b,mul_zero]

theorem covers (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (g : SpanSpace.saturated m h ℓ S) : wide m S := by
  by_cases b : ℓ = 0
  · subst ℓ
    intro f v
    obtain ⟨r,j,a,e⟩ := point s p (SpanSpace.triangle s p g) v
    have d : slice m h 0 (area r) ⊆ S :=
      fun t i => g r j t i.1 (SpanSpace.reduce a i.2)
    exact larger d (fun z => e (z r ⟨s j,ZeroPlane.normal (s j)⟩))
      (sheet m h ⟨a,cross_zero _⟩)
  rcases SpanSpace.angular s b (has_snapshot ((same_prime s).mp p)) g with z|z
  · rw [z];exact full m h _
  rw [z]
  exact sheet m h (n:=ℓ) ⟨b,cross_self _⟩

end
end Three.PlanarRates
