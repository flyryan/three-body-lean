import LineAllOrbit

/-! Every real energy is included, even when the shape derivative vanishes at launch. -/
namespace Three.LineAll
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineOrbit Filter Topology
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s t : ℝ} {ℓ : V ℝ}


open LineLaunch

theorem hull_iff (v : m.Valid r) (u : AlongLine r) (z : m.energy r.1 r.2 = h) :
    LineLaunch.test m r ↔ algebraicRates (hull m r) := by
  have k : r ∈ m.shell h (m.angular r.1 r.2) := ⟨v,z,rfl⟩
  rw [euler v]
  exact LinePhysical.euler_iff (level k) (cart_prime k) (persistent m r) (straight v u)

theorem rates (c : m.CartesianMotion I p v) (j : s∈I) (u : AlongLine (p s,v s))
    (z : m.energy (p s) (v s) = h) :
    LineLaunch.test m (p s,v s) ↔ algebraicRates (arc I p v) := by
  have k : (p s,v s) ∈ m.shell h (m.angular (p s) (v s)) := ⟨valid c _ (holds j),z,rfl⟩
  have r := same_equations c j
  rw [LineAll.hull_iff k.1 u z,←rates_iff (arc_prime c j),r.1,r.2,rates_iff (cart_prime k)]

theorem changes (c : m.CartesianMotion I p v) (j : s∈I) (u : AlongLine (p s,v s))
    (z : m.energy (p s) (v s) = h) (n : ¬ LineLaunch.test m (p s,v s)) :
    m.angular (p s) (v s) = 0 ∧ hull m (p s,v s) = chamber m h (p s,v s) ∧
    cartEquations (arc I p v) = cartEquations (chamber m h (p s,v s)) ∧
    equationsOf (arc I p v) = equationsOf (chamber m h (p s,v s)) ∧
    ¬algebraicRates (arc I p v) :=
  LineAll.ordinary c j (fun _ i => straight (valid c _ (holds j)) u _ (contains_arc c j (holds i)))
    z (mt (on_motion c j).mpr n)

theorem launch (v : m.Valid r) (u : AlongLine r) (z : m.energy r.1 r.2 = h) :
    (∃ J q w, (0:ℝ) ∈ J ∧ (q 0,w 0)=r ∧ m.CartesianMotion J q w) ∧
    (LineLaunch.test m r ↔ algebraicRates (hull m r)) ∧
    ((LineLaunch.test m r ∧ Euler m (hull m r) ∧
      ∀ q a b : Triple, (q,a)∈hull m r → (q,b)∈hull m r → b=a ∨ b=reflection m q a) ∨
     (¬LineLaunch.test m r ∧ hull m r = chamber m h r ∧
      ∀ {I p v s}, m.CartesianMotion I p v → s∈I → (p s,v s)=r →
        cartEquations (arc I p v) = cartEquations (chamber m h r) ∧
        equationsOf (arc I p v) = equationsOf (chamber m h r))) := by
  obtain ⟨J,q,w,i,d,e,k⟩ := m.local_existence v
  have g : (q 0,w 0) = r := Prod.ext d e
  refine ⟨⟨J,q,w,i,g,k⟩,LineAll.hull_iff v u z,?_⟩
  by_cases pass : LineLaunch.test m r
  · have y : r ∈ m.shell h (m.angular r.1 r.2) := ⟨v,z,rfl⟩
    have l := (euler v).mp pass
    exact Or.inl ⟨pass,l,l.reflected (level y)⟩
  right
  refine ⟨pass,?_,?_⟩
  · have a := (LineAll.changes (h:=h) k i (by rwa [g]) (by rw [d,e];exact z) (by rwa [g])).2.1
    rwa [g] at a
  intro I p v s c j l
  rw [←l]
  have y := LineAll.changes c j (by rwa [l]) (show m.energy (p s) (v s) = h from by
    change m.energy (p s,v s).1 (p s,v s).2=h
    rwa [l]) (by rwa [l])
  exact ⟨y.2.2.1,y.2.2.2.1⟩

end
end Three.LineAll
