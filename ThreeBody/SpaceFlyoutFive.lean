module

public import ThreeBody.SpaceFlyoutBounded

/-! # Five strict polynomial inequalities with the same all-energy meaning -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- No division, square root, or velocity of a colliding body occurs here.
p is the pair mass, m the total mass, a the outer mass, n and w stand
for G m and the sum of G times all pair mass products. The arguments
b, V, D are the squared pair length, the squared outer distance scaled
by p² and its radial dot product scaled by p². -/
def spare (a p m e V D : ℝ) := a*D^2-2*e*m*p*V

structure Five (a p m n e w b V D : ℝ) : Prop where
  size : (2*p)^2*b < V
  out : 0 < D
  fast : (4*n*p^3)^2*V < (D^2)^2
  room : 0 < spare a p m e V D
  surplus : (4*w*m*p^2)^2*V < (spare a p m e V D)^2

lemma compare_square {p R k : ℝ} (hp : 0 < p) (hr : 0 < R) (hk : 0 < k) (z : ℝ) :
    0 < p^3*R^2*z ∧ (k*p^2)^2*(p^2*R^2) < (p^3*R^2*z)^2 ↔ k < z*R := by
  rw [←mul_pow p R,←mul_pow]
  have hf : k*p^2*(p*R) = p^3*R*k := by ring
  have hg : p^3*R^2*z = p^3*R*(z*R) := by ring
  rw [hf,hg]
  have hh : 0 < p^3*R := by positivity
  have hl := mul_pos hh hk
  constructor
  · rintro ⟨hb,h⟩
    exact lt_of_mul_lt_mul_left ((sq_lt_sq₀ hl.le hb.le).mp h) hh.le
  intro h
  have ht := mul_lt_mul_of_pos_left h hh
  exact ⟨hl.trans ht,(sq_lt_sq₀ hl.le (hl.trans ht).le).mpr ht⟩

lemma five_iff {r R q : ℝ} (M : Masses) (e : ℝ) (ha : 0 ≤ r) (hb : 0 ≤ R) :
    let p := M.m₂+M.m₃
    Five M.m₁ p M.total (Detection.gravity M) e (Ejection.weight M) (r^2) (p^2*R^2) (p^2*q*R) ↔
      Reading M e r R q := by
  intro p
  have hp : 0 < p := add_pos M.h₂ M.h₃
  have hf : (2*p)^2*r^2 < p^2*R^2 ↔ 2*r < R := by
    rw [←mul_pow,←mul_pow,sq_lt_sq₀ (by positivity) (by positivity),
      mul_comm 2 p,mul_assoc,mul_lt_mul_iff_right₀ hp]
  suffices h : 0 < R → 0 < q →
      ((4*Detection.gravity M*p^3)^2*(p^2*R^2) < ((p^2*q*R)^2)^2 ↔
        4*Detection.gravity M < q^2*R) ∧
      ((0 < spare M.m₁ p M.total e (p^2*R^2) (p^2*q*R) ∧
        (4*Ejection.weight M*M.total*p^2)^2*(p^2*R^2) <
          (spare M.m₁ p M.total e (p^2*R^2) (p^2*q*R))^2) ↔
          4*Ejection.weight M < (outerMass M*q^2-2*e)*R) by
    constructor
    · intro hi
      have hx := hf.mp hi.size
      have hr := (mul_nonneg two_pos.le ha).trans_lt hx
      have hq := pos_of_mul_pos_right (pos_of_mul_pos_left hi.out hb) (sq_nonneg p)
      exact ⟨hx,hq,(h hr hq).1.mp hi.fast,(h hr hq).2.mp ⟨hi.room,hi.surplus⟩⟩
    intro hi
    have hr := (mul_nonneg two_pos.le ha).trans_lt hi.size
    have hw := (h hr hi.out).2.mpr hi.surplus
    exact ⟨hf.mpr hi.size,mul_pos (mul_pos (pow_pos hp _) hi.out) hr,
      (h hr hi.out).1.mpr hi.fast,hw.1,hw.2⟩
  intro hr hq
  have ht := M.total_pos
  have hn := positive_gravity M
  have hw := Ejection.weight_pos M
  constructor
  · have hf' := compare_square hp hr (show 0 < 4*Detection.gravity M*p from by positivity) (p*q^2)
    rw [show 4*Detection.gravity M*p*p^2 = 4*Detection.gravity M*p^3 by ring,
      show p^3*R^2*(p*q^2) = (p^2*q*R)^2 by ring,and_iff_right (by positivity),
      mul_assoc p, mul_comm _ p, mul_lt_mul_iff_right₀ hp] at hf'
    exact hf'
  · have hf' := compare_square hp hr (show 0 < 4*Ejection.weight M*M.total by positivity)
      (M.total*(outerMass M*q^2-2*e))
    have hh : p^3*R^2*(M.total*(outerMass M*q^2-2*e)) =
        spare M.m₁ p M.total e (p^2*R^2) (p^2*q*R) := by
      unfold spare outerMass p
      field_simp
    rw [hh, mul_assoc M.total, mul_comm (4*Ejection.weight M) M.total,
      mul_lt_mul_iff_right₀ ht] at hf'
    simpa only [mul_comm (4*Ejection.weight M) M.total] using hf'

end BoundedPair
end Tidal

end ThreeBody.Space
