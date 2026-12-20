import ReachOne

/-! At zero angular momentum polynomial tests on positions and the three distances give the exact position set. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {u : Triple} {e : V ℝ} {σ : Edge → ℝ} {J : V ℝ → Prop}


lemma represent (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : ¬algebraicRates S)
    (v : r∈m.shell h 0) (b : above S r) : r.1∈Place.positions S := by
  rcases Sphere.choice s p u n with k|k
  · exact Reach.radius s p c (triangle_required s p u k) k v b
  by_cases l : Ruler.Straight S
  · exact Reach.straight s p c u l n v b
  have a : ∃ r∈S, area r≠0 := by by_contra! g;exact l g
  exact Reach.mirror s p c u a k v b

theorem range (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : ¬algebraicRates S) (q : Triple) :
    q∈Place.positions S ↔ q.apart ∧ m.Centered q ∧ 0≤h+m.potential q ∧
      lifted S≤RingHom.ker (pick q.pair) := by
  constructor
  · rintro ⟨r,i,rfl⟩
    refine ⟨(s i).1.1,(s i).1.2.1,Place.room (s i).2.1,?_⟩
    intro t j
    rw [RingHom.mem_ker,←forget r]
    exact j _ (Set.mem_image_of_mem relative i)
  rintro ⟨a,z,e,b⟩
  obtain ⟨v,i,y,t,g⟩ := Place.radial a e
  have l : (q,v)∈m.shell h 0 := by
    refine ⟨⟨a,z,i⟩,y,?_⟩
    apply smul_right_injective (V ℝ) m.mass_pos.ne'
    change m.mass • m.angular q v=m.mass • (0:V ℝ)
    rw [←absoluteSpin m z,g,spinScale,spinSelf,smul_zero,smul_zero]
  refine represent s p c u n l ?_
  intro t j
  rw [RingHom.mem_ker,RingHom.comp_apply,forget]
  exact b j

theorem position_order (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : ¬algebraicRates S)
    (v : C ⊆ m.shell h 0) :
    Place.positions C⊆Place.positions S ↔ lifted S≤lifted C := by
  refine ⟨real,fun a => ?_⟩
  rintro _ ⟨r,i,rfl⟩
  exact represent s p c u n (v i) (comparison.mp a r i)

end
end Three.Reach
