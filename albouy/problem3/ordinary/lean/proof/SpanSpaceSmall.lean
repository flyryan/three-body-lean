import SpanSpaceNonzero

/-! A small first gap makes the energy accessible for every admissible choice of the other gap. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


lemma small (m : Data) (h : ℝ) (u : x₀≠0) :
    ∃ a : ℝ, 0<a ∧ -h<m.G*m.m₁*m.m₂/len (a • x₀) := by
  let t := 1+|-h|
  have higher : -h<t := lt_of_le_of_lt (le_abs_self _) (lt_add_of_pos_left _ zero_lt_one)
  have ht : 0<t := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hd : 0<len x₀ := Real.sqrt_pos.mpr (norm_positive u)
  let a := m.G*m.m₁*m.m₂/(t*len x₀)
  have ha : 0<a := div_pos (mul_pos (mul_pos m.hG m.h₁) m.h₂) (mul_pos ht hd)
  refine ⟨a,ha,?_⟩
  rw [length_scaled ha]
  apply lt_of_lt_of_eq higher
  symm
  apply (div_eq_iff (mul_pos ha hd).ne').mpr
  exact (div_eq_iff (mul_pos ht hd).ne' |>.mp (rfl : m.G*m.m₁*m.m₂/(t*len x₀)=a)).trans
    (by ring)

lemma radial (v : q.apart) (z : m.Centered q) (y : 0≤h+m.potential q) :
    ∃ u : Triple, (q,u)∈m.shell h 0 ∧ ∃ a : ℝ, u.pair=a • q.pair := by
  obtain ⟨u,c,e,t,g⟩ := Place.radial v y
  refine ⟨u,⟨⟨v,z,c⟩,e,?_⟩,t,g⟩
  apply smul_right_injective (V ℝ) m.mass_pos.ne'
  change m.mass • m.angular q u=m.mass • (0:V ℝ)
  rw [←absoluteSpin m z,g,spinScale,Reach.spinSelf,smul_zero,smul_zero]

lemma room (j : -h<m.G*m.m₁*m.m₂/len (q.b-q.a)) : 0≤h+m.potential q := by
  have y : 0≤m.G*m.m₂*m.m₃/len (q.c-q.b) :=
    div_nonneg (mul_pos (mul_pos m.hG m.h₂) m.h₃).le (Real.sqrt_nonneg _)
  have z : 0≤m.G*m.m₁*m.m₃/len (q.c-q.a) :=
    div_nonneg (mul_pos (mul_pos m.hG m.h₁) m.h₃).le (Real.sqrt_nonneg _)
  unfold Data.potential
  linarith

end
end Three.SpanSpace
