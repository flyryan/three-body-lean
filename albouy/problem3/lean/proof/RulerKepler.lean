import RulerSingle

/-! The collinear family with fixed nonzero angular momentum has one common Euler central configuration and an attractive inverse-square acceleration. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : ℝ}


def μ (m : Data) (t : ℝ) := -(m.G*leftForce m t)
def weight (m : Data) (t : ℝ) := m.m₁*m.m₂+m.m₂*m.m₃*t^2+m.m₁*m.m₃*(1+t)^2
def spin (m : Data) (t : ℝ) (ℓ : V ℝ) := (weight m t)⁻¹ • m.mass • ℓ

lemma weight_pos (m : Data) (t : ℝ) : 0<weight m t :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos m.h₁ m.h₂)
    (mul_nonneg (mul_pos m.h₂ m.h₃).le (_root_.sq_nonneg _)))
    (mul_nonneg (mul_pos m.h₁ m.h₃).le (_root_.sq_nonneg _))

lemma spin_ne (m : Data) (t : ℝ) (l : ℓ≠0) : spin m t ℓ≠0 :=
  smul_ne_zero (inv_ne_zero (weight_pos _ _).ne') (smul_ne_zero m.mass_pos.ne' l)

lemma Alike.spin (b : Alike m r t) (k : r∈m.shell h ℓ) :
    x r.1.pair ×₃ x r.2.pair=Ruler.spin m t ℓ := by
  have a := read k
  rw [moment,map_rot,read_q k.1,read_v k.1,read_scalar k.1,read_scalar k.1,
    read_scalar k.1,scaled _ _ _ t b.pos b.vel] at a
  change weight m t • _=m.mass • ℓ at a
  rw [Ruler.spin,←a,inv_smul_smul₀ (weight_pos _ _).ne']

lemma central.attractive (c : central m t) : 0<μ m t :=
  neg_pos.mpr (mul_neg_of_pos_of_neg m.hG c.sign)

lemma Alike.acceleration (b : Alike m r t) :
    (m.acceleration r.1).pair=(-(μ m t)/(len (x r.1.pair))^3) • r.1.pair := by
  have a := (direct m b.pos).1
  rw [factor,div_mul_eq_mul_div] at a
  have h : y (m.acceleration r.1).pair=(m.G*leftForce m t/(len (x r.1.pair))^3) •
      y r.1.pair := by rw [b.acc,a,b.pos,smul_comm]
  rw [μ,neg_neg]
  funext i
  rcases i with i|i
  · exact congrFun a i
  exact congrFun h i

theorem kepler (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (l : ℓ≠0) (a : Straight S) :
    ∃ (t k : ℝ) (j : V ℝ), t≠0 ∧ 1+t≠0 ∧ 0<k ∧ j≠0 ∧
      ∀ r∈S, y r.1.pair=t • x r.1.pair ∧ y r.2.pair=t • x r.2.pair ∧
        x r.1.pair ×₃ x r.2.pair=j ∧
        (m.acceleration r.1).pair=(-k/(len (x r.1.pair))^3) • r.1.pair := by
  obtain ⟨t,b,g⟩ := same s p u l a
  exact ⟨t,μ m t,spin m t ℓ,b.1,b.2.1,b.attractive,spin_ne m t l,
    fun r i => ⟨(g r i).pos,(g r i).vel,(g r i).spin (s i),(g r i).acceleration⟩⟩

end
end Three.Ruler
