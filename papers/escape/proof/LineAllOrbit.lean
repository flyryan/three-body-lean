import LinePhysicalFinal

/-! Every ordinary changing collinear orbit has its entire ordered chamber as its algebraic hull. -/
namespace Three.LineAll
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineOrbit Filter Topology
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {ℓ : V ℝ}


theorem ordinary (c : m.CartesianMotion I p v) (j : s∈I)
    (a : ∀ t∈I, area (p t,v t)=0) (z : m.energy (p s) (v s) = h)
    (b : ¬SingleShape (arc I p v)) :
    m.angular (p s) (v s) = 0 ∧ hull m (p s,v s) = chamber m h (p s,v s) ∧
    cartEquations (arc I p v) = cartEquations (chamber m h (p s,v s)) ∧
    equationsOf (arc I p v) = equationsOf (chamber m h (p s,v s)) ∧
    ¬algebraicRates (arc I p v) := by
  have y : (p s,v s) ∈ m.shell h (m.angular (p s) (v s)) := ⟨valid c _ (holds j),z,rfl⟩
  have d := straight_hull c j a
  have u := persistent m (p s,v s)
  have f : ¬algebraicRates (hull m (p s,v s)) := by
    intro k
    obtain ⟨t,i⟩ := (LinePhysical.shape_iff (level y) (cart_prime y) u d).mpr k
    exact b ⟨t,fun _ k => i _ (contains_arc c j k)⟩
  have ℓ := straight_zero (level y) (cart_prime y) u d f
  have y₀ : (p s,v s) ∈ m.shell h 0 := ⟨y.1,z,ℓ⟩
  have l := complete y₀ d f
  have r := same_equations c j
  refine ⟨ℓ,l,by rw [←l,r.1],by rw [←l,equations y.1,exact_ideal c j],?_⟩
  rw [←rates_iff (arc_prime c j),r.1,r.2,rates_iff (cart_prime y)]
  exact f

theorem two_dates (c : m.CartesianMotion I p v) (j : s∈I)
    (a : ∀ t∈I, area (p t,v t)=0) (z : m.energy (p s) (v s) = h)
    {t : ℝ} (i : t∈I) (b : ratio (p t).pair ≠ ratio (p s).pair) :
    cartEquations (arc I p v) = cartEquations (chamber m h (p s,v s)) := by
  apply (fun f => (ordinary c j a z f).2.2.1)
  rintro ⟨r,k⟩
  have e (t) (i : t ∈ I) : ratio (p t).pair = r := by
    have y₀ : y (p t).pair = r • x (p t).pair := k _ (holds i)
    rw [ratio,y₀,dot_mul,mul_div_cancel_right₀ _ (norm_positive (x_ne (valid c _ (holds i)))).ne']
  exact b ((e t i).trans (e s j).symm)

end
end Three.LineAll
