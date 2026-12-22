import ExitScaleneRatesFinite

/-! Infinite fibres outside any position equation that misses at least one point of the arc. -/
namespace Three.ExitScaleneRates
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitWave ExitNormal RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitSpatial MvPolynomial
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple} {S : Set Snapshot}
  {d E : ℝ} {ℓ : V ℝ} {n : V ℝ}


variable (c : m.CartesianMotion I p u₁) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (k : S ⊆ m.shell E ℓ) (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r : (p s,u₁ s)∈S)
include c i j a l k o e r

theorem infinite {f : R} (w : f∉positionEquations (Trace.arc I p u₁)) :
    ∃ q : Triple, eval q.pair f≠0 ∧ Set.Infinite {u : Triple | (q,u)∈S} := by
  by_contra! d
  rw [(Trace.same_equations c i).2] at w
  apply least c i j a l
  refine ⟨f,w,fun q t=>?_⟩
  exact (d q t).subset fun _ h=>Trace.smallest k e o r h

theorem every {f : R} (y : ∀ q : Triple,eval q.pair f≠0 →
    Set.Finite {u : Triple | (q,u)∈S}) :
    ∀ t∈I,eval (p t).pair f=0 := by
  intro t z
  by_contra d
  have w : f∉positionEquations (Trace.arc I p u₁) :=
    fun h=>d (h (p t,u₁ t) (Trace.holds z))
  obtain ⟨q,g,b⟩:=infinite c i j a l k o e r w
  exact b (y q g)

theorem some : ∃ q : Triple,Set.Infinite {u : Triple | (q,u)∈S} := by
  by_contra! z
  have w:=every c i j a l k o e r (f:=1) (fun q _=>z q) s i
  simp only [map_one,one_ne_zero] at w

end
end Three.ExitScaleneRates
