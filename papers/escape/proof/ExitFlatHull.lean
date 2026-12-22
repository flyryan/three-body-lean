import ExitDimensionFinal

/-! A single planar state determines the whole physical slice of its motion. -/
namespace Three.ExitFlat
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates 
variable {m : Data} {p u : ℝ → Triple} {I : Set ℝ} {v : Point} {s : ℝ}
  {n ℓ : V ℝ} {h : ℝ} {S : Set Snapshot}


theorem complete (c : m.CartesianMotion I p u) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (z : (p s,u s)∈slice m h ℓ n) (d : n≠0) :
    Trace.hull m (p s,u s)=slice m h ℓ n := by
  have b : Trace.hull m (p s,u s) ⊆ slice m h ℓ n :=
    fun _ k=>⟨Trace.level z.1 k,Trace.keep_plane z.1.1 z.2 _ k⟩
  rcases b.eq_or_ssubset with e|e
  · exact e
  have r := ExitDimension.ceiling c i j a l
  rw [(Trace.same_equations c i).1] at r
  have y := PlaneGap.strict e d (Trace.persistent m _) (Trace.closed z.1)
  exact False.elim ((by norm_num : ¬(8:ℕ∞) ≤ 7) (y.trans r))

theorem equations (c : m.CartesianMotion I p u) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (z : (p s,u s)∈slice m h ℓ n) (d : n≠0) :
    equationsOf (Trace.arc I p u)=equationsOf (slice m h ℓ n) ∧
    cartEquations (Trace.arc I p u)=cartEquations (slice m h ℓ n) ∧
    (cartEquations (Trace.arc I p u)).height = 6 := by
  have k := complete c i j a l z d
  have e := (Trace.same_equations c i).1
  rw [k] at e
  refine ⟨?_,e,by rw [e];exact (PlaneGap.properties m h (compatible.of_point d z)).2.2.2.1⟩
  rw [Trace.exact_ideal c i,←Trace.equations z.1.1,k]

end
end Three.ExitFlat
