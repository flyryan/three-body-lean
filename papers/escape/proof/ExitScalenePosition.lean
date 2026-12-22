import ExitTransferFinal

/-! Ordinary position slopes alone imply all-degree independence of the three squared distances. -/
namespace Three.ExitScalene
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed RealPhase.Data ExitTransfer
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ→Triple} {S : Set Snapshot}


open MvPolynomial

theorem relative_law (c : m.Motion I z) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (z t).1) atTop (𝓝 v))
    (e : ∀ t∈I, eval (ImpulseSieve.speed (z t).1) f=0) : f=0 := by
  obtain ⟨s,a,b⟩:= (j.and (represented c j h l)).exists
  exact at_chart c a b e

def lengths (p : Triple) (i : Edge) : ℝ := RealPhase.dist p.pair i ^ 2

lemma equal (p : Triple) : lengths p=ImpulseSieve.speed p.pair :=
  funext (distances _)

theorem ordinary (c : m.CartesianMotion I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (e : ∀ t∈I, eval (lengths (p t)) f=0) : f=0 := by
  exact relative_law c.project j h l fun t i=>by
    simpa only [equal] using e t i

theorem preserved (c : m.CartesianMotion I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (a : s∈I) (b : (p s,u s)∈S) (r : m.Persists S)
    (e : ∀ x∈S, eval (lengths x.1) f=0) : f=0 :=
  ordinary c j h l (fun t i=>e (p t,u t) (r c a i b))

end
end Three.ExitScalene
