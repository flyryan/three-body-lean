import PlaceTangent

/-! Halving all lengths leaves strictly positive kinetic energy available, even from a state at rest. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ}


lemma shrink (x : Point) (i : Edge) (k : 0<a) :
    dist (a • x) i=a*dist x i := lengthScale (Axial.scale a i false x) k

lemma halfPrice (m : Data) (x : Point) :
    m.potential (m.body (((1:ℝ)/2) • x))=2*m.potential (m.body x) := by
  rw [energy_q,energy_q]
  have i (j : Edge) := shrink x j (by norm_num : (0:ℝ)<1/2)
  rw [i .x,i .y,i .z]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul,inv_inv]
  ring

lemma price (m : Data) (l : q.apart) : 0<m.potential q := by
  have p (i : Edge) : 0<dist q.pair i :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (q.admissible.mpr l i).symm
  rw [Data.potential,←q.dist_x,←q.dist_y,←q.dist_z]
  have p₁ := mul_pos m.hG m.h₁
  have p₂ := mul_pos m.hG m.h₂
  exact add_pos (add_pos (div_pos (mul_pos p₁ m.h₂) (p _))
    (div_pos (mul_pos p₂ m.h₃) (p _))) (div_pos (mul_pos p₁ m.h₃) (p _))

lemma reduce (i : q.apart) (c : m.Centered q) (e : 0≤h+m.potential q) :
    Apart (((1:ℝ)/2) • q.pair) ∧ 0<h+m.potential (m.body (((1:ℝ)/2) • q.pair)) := by
  refine ⟨fun j => ?_,?_⟩
  · rw [shrink _ _ (by norm_num : (0:ℝ)<1/2)]
    exact mul_ne_zero (by norm_num) (q.admissible.mpr i j)
  rw [halfPrice,m.centered_body c]
  linarith [price m i]

end
end Three.Place
