import LineLaunchCriterion

/-! A launch-only decision for collinear zero-energy arcs, including an instant of stationary shape. -/
namespace Three.LineLaunch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineOrbit Filter Topology
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {t : ℝ} {ℓ : V ℝ}


theorem hull_iff (v : m.Valid r) (u : AlongLine r) (z : m.energy r.1 r.2 = 0) :
    test m r ↔ algebraicRates (hull m r) := by
  have k : r ∈ m.shell 0 (m.angular r.1 r.2) := ⟨v,z,rfl⟩
  rw [euler v]
  exact euler_iff (level k) (cart_prime k) (persistent m r) (straight v u) (Or.inr rfl)

theorem rates (c : m.CartesianMotion I p v) (j : s∈I) (u : AlongLine (p s,v s))
    (z : m.energy (p s) (v s) = 0) :
    test m (p s,v s) ↔ algebraicRates (arc I p v) := by
  have k : (p s,v s) ∈ m.shell 0 (m.angular (p s) (v s)) := ⟨valid c _ (holds j),z,rfl⟩
  have r := same_equations c j
  rw [hull_iff k.1 u z,←rates_iff (arc_prime c j),r.1,r.2,rates_iff (cart_prime k)]

theorem changes (c : m.CartesianMotion I p v) (j : s∈I) (u : AlongLine (p s,v s))
    (z : m.energy (p s) (v s) = 0) (n : ¬ test m (p s,v s)) :
    m.angular (p s) (v s) = 0 ∧ hull m (p s,v s) = chamber m 0 (p s,v s) ∧
    cartEquations (arc I p v) = cartEquations (chamber m 0 (p s,v s)) ∧
    equationsOf (arc I p v) = equationsOf (chamber m 0 (p s,v s)) ∧
    ¬algebraicRates (arc I p v) :=
  LineOrbit.ordinary c j (fun _ i => straight (valid c _ (holds j)) u _ (contains_arc c j (holds i)))
    z (mt (on_motion c j).mpr n)

theorem launch (v : m.Valid r) (u : AlongLine r) (z : m.energy r.1 r.2 = 0) :
    (∃ J q w, (0:ℝ) ∈ J ∧ (q 0,w 0)=r ∧ m.CartesianMotion J q w) ∧
    (test m r ↔ algebraicRates (hull m r)) ∧
    ((test m r ∧ Euler m (hull m r) ∧
      ∀ q a b : Triple, (q,a)∈hull m r → (q,b)∈hull m r → b=a ∨ b=reflection m q a) ∨
     (¬test m r ∧ hull m r = chamber m 0 r ∧
      ∀ {I p v s}, m.CartesianMotion I p v → s∈I → (p s,v s)=r →
        cartEquations (arc I p v) = cartEquations (chamber m 0 r) ∧
        equationsOf (arc I p v) = equationsOf (chamber m 0 r))) := by
  obtain ⟨J,q,w,i,d,e,k⟩ := m.local_existence v
  have g : (q 0,w 0) = r := Prod.ext d e
  refine ⟨⟨J,q,w,i,g,k⟩,hull_iff v u z,?_⟩
  by_cases h : test m r
  · have y : r ∈ m.shell 0 (m.angular r.1 r.2) := ⟨v,z,rfl⟩
    have l := (euler v).mp h
    exact Or.inl ⟨h,l,l.reflected (level y)⟩
  right
  refine ⟨h,?_,?_⟩
  · have a := (changes k i (by rwa [g]) (by rw [d,e];exact z) (by rwa [g])).2.1
    rwa [g] at a
  intro I p v s c j l
  rw [←l]
  have y := changes c j (by rwa [l]) (show m.energy (p s) (v s) = 0 from by
    change m.energy (p s,v s).1 (p s,v s).2=0
    rwa [l]) (by rwa [l])
  exact ⟨y.2.2.1,y.2.2.2.1⟩

end
end Three.LineLaunch
