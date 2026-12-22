import ExitOrdinaryMotion

/-! Five independent measurements along a physical trajectory and finiteness on every forward subray. -/
namespace Three.ExitOrdinary
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitSensor
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple}


open ExitScalene ExitWitness

def five (I : Set ℝ) (p u : ℝ → Triple) :=
  ∃ a : Label → Phase, Three.Radial.Free sc (equationsOf (Trace.arc I p u)) a ∧
    ∀ f : MvPolynomial Label ℝ, f ≠ 0 → ∀ s ∈ I,
      {t : ℝ | s≤t ∧ MvPolynomial.eval (Window.point p u t ∘ a) f = 0}.Finite

theorem measured (c : Newton m I p u₁) (j : ∀ᶠ t in atTop,t∈I)
    (h : Scalene v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v)) :
    five I p u₁ := by
  obtain ⟨a,e⟩ := free c j h l
  refine ⟨a,e,fun f n s i=>?_⟩
  have b : MvPolynomial.eval₂Hom sc a f ∉ equationsOf (Trace.arc I p u₁) :=
    fun r=>n (e f r)
  apply (finite c j h l b i).subset
  rintro t ⟨w,z⟩
  have k := ExitEventually.after c.center j i w
  exact ⟨w,(ExitResult.evaluate (z:=relative (p t,u₁ t)) (c.project.ok t k) a f).trans z⟩

theorem cartesian (c : Newton m I p u₁) (j : ∀ᶠ t in atTop,t∈I)
    (h : Scalene w.pair)
    (a : Tendsto (fun t=>t⁻¹ • (p t).a) atTop (𝓝 w.a))
    (b : Tendsto (fun t=>t⁻¹ • (p t).b) atTop (𝓝 w.b))
    (d : Tendsto (fun t=>t⁻¹ • (p t).c) atTop (𝓝 w.c)) :
    five I p u₁ :=
  measured c j h (slopes a b d)

theorem attained (m : Data) (w : Triple) (h : Scalene w.pair) :
    ∃ I : Set ℝ, ∃ p u : ℝ → Triple, Newton m I p u ∧ Ici (0:ℝ)⊆I ∧
      tends (fun t=>ScaleRay.times3 t⁻¹ (p t)) w ∧ tends u w ∧ five I p u := by
  obtain ⟨I,p,u,c,d,a,b⟩:=prescribed m w (w.admissible.mp h.apart)
  have j : ∀ᶠ t in atTop,t∈I := (eventually_ge_atTop (0:ℝ)).mono fun _ q=>d q
  exact ⟨I,p,u,c,d,a,b,cartesian c j h a.1 a.2.1 a.2.2⟩

end
end Three.ExitOrdinary
