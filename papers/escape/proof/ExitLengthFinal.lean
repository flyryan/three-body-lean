import ExitLengthNorm

/-! The three Euclidean lengths themselves satisfy no polynomial identity on an escaping scalene arc. -/
namespace Three.ExitLength
noncomputable section
open RealPhase
open MvPolynomial
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane RealPhase.Data ExitScalene ExitEventually
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple}


def readings (p : Triple) (i : Edge) : ℝ := RealPhase.dist p.pair i

theorem future (c : Newton m I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (a : f≠0) (i : s∈I) :
    {t : ℝ | s≤t ∧ eval (readings (p t)) f=0}.Finite := by
  obtain ⟨g,b,e⟩:=transport a
  apply (ExitEventually.future c j h l b i).subset
  rintro t ⟨w,r⟩
  exact ⟨w,e _ r⟩

theorem cartesian {w : Triple} (c : Newton m I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene w.pair)
    (a : Tendsto (fun t=>t⁻¹ • (p t).a) atTop (𝓝 w.a))
    (b : Tendsto (fun t=>t⁻¹ • (p t).b) atTop (𝓝 w.b))
    (d : Tendsto (fun t=>t⁻¹ • (p t).c) atTop (𝓝 w.c))
    (k : f≠0) (i : s∈I) :
    {t : ℝ | s≤t ∧ eval (readings (p t)) f=0}.Finite :=
  future c j h (slopes a b d) k i

theorem free (c : Newton m I p u) (j : ∀ᶠ t in atTop, t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (e : ∀ t∈I,eval (readings (p t)) f=0) : f=0 := by
  by_contra a
  obtain ⟨g,b,w⟩:=transport a
  apply b
  exact ExitScalene.free c j h l fun t i=>w _ (e t i)

end
end Three.ExitLength
