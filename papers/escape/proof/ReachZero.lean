import ReachArrival

/-! At zero angular momentum any lifted position in the accessible energy region is actually represented. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {u : Triple} {e : V ℝ} {σ : Edge → ℝ} {J : V ℝ → Prop}


lemma same (j : r.1=q) (b : above S r) (u : Triple) : above S (q,u) := by
  subst q
  intro f i
  have a := RingHom.mem_ker.mp (b i)
  rw [RingHom.comp_apply,forget] at a
  rw [RingHom.mem_ker,RingHom.comp_apply,forget]
  exact a

lemma fitsRadius (m : Data) (x : Point) (z : ℝ) : Fits m x (z • x) := by
  refine ⟨z,0,0,z,?_,?_⟩
  · simp [skew]
  rw [Sphere.mix,zero_smul,zero_smul,zero_add,add_zero]
  funext i
  rcases i with i|i <;>rfl

theorem radius (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (a : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (v : r∈m.shell h 0) (b : above S r) : r.1∈Place.positions S := by
  obtain ⟨u,i,e,t,g⟩ := Place.radial v.1.1 (Place.room v.2.1)
  have y : (r.1,u)∈m.shell h 0 := by
    refine ⟨⟨v.1.1,v.1.2.1,i⟩,e,?_⟩
    apply smul_right_injective (V ℝ) m.mass_pos.ne'
    change m.mass • m.angular r.1 u=m.mass • (0:V ℝ)
    rw [←absoluteSpin m v.1.2.1,g,spinScale,spinSelf,smul_zero,smul_zero]
  refine ⟨(r.1,u),stationary s p c a k y (Reach.same rfl b u) ?_,rfl⟩
  change Fits m r.1.pair u.pair
  rw [g]
  exact fitsRadius _ _ _

end
end Three.Reach
