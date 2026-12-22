import ExitFlatHull

/-! Any algebraic preserved family meeting such an arc contains the entire common slice. -/
namespace Three.ExitFlat
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates 
variable {m : Data} {p u : ℝ → Triple} {I : Set ℝ} {v : Point} {s : ℝ}
  {n ℓ : V ℝ} {h : ℝ} {S : Set Snapshot}


variable (c : m.CartesianMotion I p u) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
include c i j a l

theorem contains (k : S ⊆ m.shell h ℓ) (b : m.Persists S) (e : m.algebraicOnEnergy h S)
    (r : (p s,u s)∈S) (d : n≠0) (q : inPlane n (p s,u s)) :
    slice m h ℓ n ⊆ S := by
  rw [←complete c i j a l ⟨k r,q⟩ d]
  exact Trace.smallest k e b r

theorem result (k : S ⊆ m.shell h ℓ) (prime : (cartEquations S).IsPrime)
    (b : m.Persists S) (e : m.algebraicOnEnergy h S)
    (r : (p s,u s)∈S) (d : n≠0) (q : inPlane n (p s,u s)) :
    (cartEquations S).height = (positionEquations S).height + 4 ∧
    SpanSpace.saturated m h ℓ S ∧ wide m S ∧ ¬finiteRates S ∧
    (ℓ ≠ 0 → S = m.shell h ℓ ∨ S = slice m h ℓ n) := by
  have g := compatible.of_point (ℓ:=ℓ) (m:=m) (h:=h) (r:=(p s,u s)) d ⟨k r,q⟩
  have y := of_sheet k prime b e g (contains c i j a l k b e r d q)
  have w := covers k prime y
  refine ⟨(SpanSpace.sufficient k prime y).2,y,w,excludes w,fun t=>?_⟩
  rw [PlaneGap.spinning m h g t]
  exact SpanSpace.angular k t ⟨_,r⟩ y

end
end Three.ExitFlat
