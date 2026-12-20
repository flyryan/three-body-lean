import PoleClockDrift

/-! Tracking two analytic coefficients even when a denominator vanishes later in the orbit. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O : Set E} {x : E} {F G H : ℝ × E → ℝ}


/-- A quotient required to be regular only at the chosen point.
Its factors continue along a full turn of the limiting field. -/
def Fraction (O : Set E) (x : E) (H : ℝ × E → ℝ) :=
  ∃ f g, Ready O f ∧ Ready O g ∧ g (0,x) ≠ 0 ∧ H = fun z => f z / g z

theorem Fraction.analytic (h : Fraction O x H) (e : x ∈ O) : AnalyticAt ℝ H (0,x) := by
  obtain ⟨f,g,p,q,r,rfl⟩ := h
  exact (p.analytic e).div (q.analytic e) r

theorem Fraction.tail (h : Fraction O x H) (e : x ∈ O) :
    ∃ J, Fraction O x J ∧ H =ᶠ[𝓝 ((0:ℝ),x)] fun w => front H w.2 + w.1 * J w := by
  obtain ⟨f,g,p,q,r,rfl⟩ := h
  obtain ⟨f₁,a,u⟩ := p.tail
  obtain ⟨g₁,b,v⟩ := q.tail
  have c := (a.mul q.freeze).sub (b.mul p.freeze)
  have d := q.mul q.freeze
  refine ⟨_,⟨_,_,c,d,mul_ne_zero r r,rfl⟩,?_⟩
  filter_upwards [u x e,v x e,(q.analytic e).continuousAt.eventually_ne r,
    (q.freeze.analytic e).continuousAt.eventually_ne r] with z j k a b
  simp only [front]
  field_simp
  rw [j,k]
  ring

theorem Fraction.period {K : E → E} {v : ℝ} (h : Fraction O x H)
    (c : Cycle O K x) (d : ∀ᶠ t in 𝓝 (0:ℝ), slope K (front H) (c.point t) = v) : v = 0 := by
  obtain ⟨f,g,p,q,r,rfl⟩ := h
  exact c.no_drift p.front q.front r d

end
end Three.PoleClock
