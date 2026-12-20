import LineOrbitDirection

/-! An ordinary changing-shape collinear arc detects every equation of its chamber -/
namespace Three.LineOrbit
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


theorem ordinary (c : m.CartesianMotion I p v) (j : s∈I)
    (a : ∀ t∈I, area (p t,v t)=0) (z : m.energy (p s) (v s) = 0)
    (b : ¬SingleShape (arc I p v)) :
    m.angular (p s) (v s) = 0 ∧ hull m (p s,v s) = chamber m 0 (p s,v s) ∧
    cartEquations (arc I p v) = cartEquations (chamber m 0 (p s,v s)) ∧
    equationsOf (arc I p v) = equationsOf (chamber m 0 (p s,v s)) ∧
    ¬algebraicRates (arc I p v) := by
  have y : (p s,v s) ∈ m.shell 0 (m.angular (p s) (v s)) := ⟨valid c _ (holds j),z,rfl⟩
  have d := straight_hull c j a
  have u := persistent m (p s,v s)
  have f : ¬algebraicRates (hull m (p s,v s)) := by
    intro k
    obtain ⟨t,i⟩ := (shape_iff (level y) (cart_prime y) u d (Or.inr rfl)).mpr k
    exact b ⟨t,fun _ k => i _ (contains_arc c j k)⟩
  have ℓ := straight_zero (level y) (cart_prime y) u d f
  have y₀ : (p s,v s) ∈ m.shell 0 0 := ⟨y.1,z,ℓ⟩
  have l := complete y₀ d f
  have r := same_equations c j
  refine ⟨ℓ,l,by rw [←l,r.1],by rw [←l,equations y.1,exact_ideal c j],?_⟩
  rw [←rates_iff (arc_prime c j),r.1,r.2,rates_iff (cart_prime y)]
  exact f

theorem two_dates (c : m.CartesianMotion I p v) (j : s∈I)
    (a : ∀ t∈I, area (p t,v t)=0) (z : m.energy (p s) (v s) = 0)
    {t : ℝ} (i : t∈I) (b : ratio (p t).pair ≠ ratio (p s).pair) :
    cartEquations (arc I p v) = cartEquations (chamber m 0 (p s,v s)) := by
  apply (fun h => (ordinary c j a z h).2.2.1)
  rintro ⟨r,k⟩
  have e (t) (i : t ∈ I) : ratio (p t).pair = r := by
    have y₀ : y (p t).pair = r • x (p t).pair := k _ (holds i)
    rw [ratio,y₀,dot_mul,mul_div_cancel_right₀ _ (norm_positive (x_ne (valid c _ (holds i)))).ne']
  exact b ((e t i).trans (e s j).symm)

end
end Three.LineOrbit
