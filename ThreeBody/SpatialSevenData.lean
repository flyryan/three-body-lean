module

public import ThreeBody.SpatialHours
public import ThreeBody.SevenVelocity

/-! # Initial invariants for a strongly interacting spatial example -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Seven (masses initial velocities vector)

def axis₁ : E := EuclideanSpace.single 1 1
def axis₂ : E := EuclideanSpace.single 2 1

lemma initial_sides :
    ‖initial.2.1 - initial.1‖ = 5 ∧ ‖initial.2.2 - initial.2.1‖ = 3 ∧
    ‖initial.2.2 - initial.1‖ = 4 := by
  have h (v : E) {a : ℝ} (ha : 0 ≤ a) (he : ⟪v,v⟫ = a^2) : ‖v‖ = a := by
    rw [real_inner_self_eq_norm_sq] at he
    exact (sq_eq_sq₀ (norm_nonneg _) ha).mp he
  refine ⟨h _ (by norm_num) ?_,h _ (by norm_num) ?_,h _ (by norm_num) ?_⟩
  all_goals
    simp only [PiLp.inner_apply,Fin.sum_univ_three]
    norm_num [initial,vector,Real.inner_apply]

lemma ordinary_seven : Sundman.ordinary initial := by
  obtain ⟨a,b,c⟩ := initial_sides
  rw [←norm_sub_rev initial.1] at c
  exact (ordinary_edges _).mpr ⟨norm_pos_iff.mp (by rw [a];norm_num),
    norm_pos_iff.mp (by rw [b];norm_num),norm_pos_iff.mp (by rw [c];norm_num)⟩

lemma initial_inertia : masses.spread initial = 60 := by
  obtain ⟨a,b,c⟩ := initial_sides
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,a,b,c]
  norm_num [masses,Masses.total]

lemma initial_radial : masses.relative initial (velocities 1) = 9/1000000 := by
  norm_num [Masses.relative,Masses.total,masses,initial,velocities,vector,
    PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]

lemma initial_energy :
    masses.energyOf initial (velocities 1) = -307599711999937/24000000000000 := by
  obtain ⟨a,b,c⟩ := initial_sides
  rw [Masses.energyOf,Masses.binding,a,b,c]
  simp only [Masses.spread,Masses.relative,PiLp.inner_apply,Fin.sum_univ_three]
  norm_num [Masses.total,masses,velocities,vector,Real.inner_apply]

lemma initial_spin {r : ℝ} (hr : r ≠ 0) :
    masses.angular initial (velocities r) axis₁ axis₂ ≠ 0 := by
  rw [axis₁,axis₂,Seven.spin_value]
  exact div_ne_zero (mul_ne_zero (by norm_num) hr) (by norm_num)

lemma initial_reserve :
    reserve (masses.angular initial (velocities 1) axis₁ axis₂) axis₁ axis₂ = 1/125000 := by
  rw [axis₁,axis₂,Seven.spin_value,reserve]
  norm_num

end Horizon

end ThreeBody.Space
