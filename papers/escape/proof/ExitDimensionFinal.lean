import ExitDimensionCount

/-! An upper bound on ordinary Cartesian height for every motion in the specified escape class. -/
namespace Three.ExitDimension
noncomputable section
open Filter Topology MvPolynomial RealPhase RealPhase.Data Cardinal Algebra
variable {ι : Type} {P : Ideal Phase} {a : ι → Phase}


variable {m : Data} {p u : ℝ → Triple} {I : Set ℝ} {v : Point} {s : ℝ}
open ExitPlane

theorem ceiling (c : m.CartesianMotion I p u) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (h : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v)) :
    (cartEquations (Trace.arc I p u)).height ≤ 7 := by
  obtain ⟨x,b⟩:=ExitOrdinary.ordinary c j h l
  rw [cartesian_count (Trace.valid c)]
  apply seven _ b
  rw [Trace.exact_ideal c i]
  exact Trace.prime _ _

theorem shared {S : Set Snapshot} (c : m.CartesianMotion I p u) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (h : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (r : (p s,u s) ∈ S) (a : m.Persists S) :
    (cartEquations S).height ≤ 7 := by
  have e : Trace.arc I p u ⊆ S := by
    rintro _ ⟨t,k,rfl⟩
    exact a c i k r
  exact (Ideal.height_mono (show cartEquations S ≤ cartEquations (Trace.arc I p u)
    from fun _ z _ w=>z _ (e w))).trans (ceiling c i j h l)

end
end Three.ExitDimension
