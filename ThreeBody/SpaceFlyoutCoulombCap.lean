module

public import ThreeBody.SpaceFlyoutCoulombLower

/-! # Upper and limiting energy for a rational launch -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Enclosures hiding Point point
open Search (Positions Point point realize)
variable {p : Problem} {m : ℕ}

open BoundedPair (Trial Five spare)

def sqQ (x : Point) := dotQ x x

def capQ (p : Problem) (n : ℕ) : ℚ :=
  let K := p.a*p.b/(p.a+p.b+p.c) * sqQ (p.V.2.1-p.V.1) +
    p.b*p.c/(p.a+p.b+p.c) * sqQ (p.V.2.2-p.V.2.1) +
    p.a*p.c/(p.a+p.b+p.c) * sqQ (p.V.2.2-p.V.1)
  K/2 - (p.g*p.a*p.b * belowQ (sqQ (p.X.2.1-p.X.1)) n +
    p.g*p.b*p.c * belowQ (sqQ (p.X.2.2-p.X.2.1)) n +
    p.g*p.a*p.c * belowQ (sqQ (p.X.2.2-p.X.1)) n)

lemma dotQ_value (x y : Point) : (dotQ x y : ℝ) = ⟪point x,point y⟫ := by
  simp [point,dotQ,dot3]

lemma point_diff (x y : Point) : point (x-y) = point x - point y := by
  ext i
  simp [point]

lemma sqQ_value (x y : Point) : (sqQ (x-y) : ℝ) = ‖point x-point y‖^2 := by
  rw [sqQ,dotQ_value,point_diff,real_inner_self_eq_norm_sq]

lemma cap_eq (hp : p.Valid) (n : ℕ) :
    let A := (p.system hp).physical
    (capQ p n : ℝ) = A.spread (realize p.V) / 2 -
      (A.G*A.m₁*A.m₂ * (belowQ (sqQ (p.X.2.1-p.X.1)) n : ℝ) +
       A.G*A.m₂*A.m₃ * (belowQ (sqQ (p.X.2.2-p.X.2.1)) n : ℝ) +
       A.G*A.m₁*A.m₃ * (belowQ (sqQ (p.X.2.2-p.X.1)) n : ℝ)) := by
  simp only [capQ,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
    Problem.system,System.physical,Number.val_known,Masses.spread,Masses.relative,
    Masses.total,realize,sqQ,dotQ_value,point_diff]

lemma cap_witness {x y : Point} (hx : x ≠ y) :
    (∀ n, (belowQ (sqQ (x-y)) n : ℝ) ≤ 1/‖point x-point y‖) ∧
    Tendsto (fun n => (belowQ (sqQ (x-y)) n : ℝ)) atTop (𝓝 (1/‖point x-point y‖)) := by
  have hp : 0 < ‖point x-point y‖ := norm_sub_pos_iff.mpr (point_injective.ne hx)
  exact ⟨below_le hp (sqQ_value x y),below_limit hp (sqQ_value x y)⟩

theorem cap_bounds (hp : p.Valid) :
    let A := (p.system hp).physical
    let E := A.energyOf (realize p.X) (realize p.V)
    (∀ n, E ≤ (capQ p n : ℝ)) ∧ Tendsto (fun n => (capQ p n : ℝ)) atTop (𝓝 E) := by
  intro A E
  obtain ⟨h₁,h₂,h₃⟩ := hp.2.2.2.2
  obtain ⟨l₁,c₁⟩ := cap_witness h₁
  obtain ⟨l₂,c₂⟩ := cap_witness h₂
  obtain ⟨l₃,c₃⟩ := cap_witness h₃.symm
  have hc := (((c₁.const_mul (A.G*A.m₁*A.m₂)).add
    (c₂.const_mul (A.G*A.m₂*A.m₃))).add (c₃.const_mul (A.G*A.m₁*A.m₃)))
  have hd := (tendsto_const_nhds (x:=A.spread (realize p.V)/2)).sub hc
  simp only [mul_one_div] at hd
  simp only [cap_eq hp,E,Masses.energyOf,Masses.binding,realize]
  refine ⟨fun n => sub_le_sub_left ?_ _,hd⟩
  have step (x r s : ℝ) (hx : 0 ≤ x) (h : s ≤ 1/r) : x*s ≤ x/r := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h hx
  exact add_le_add (add_le_add (step _ _ _ ((mul_pos (mul_pos A.grav A.h₁) A.h₂).le) (l₁ n))
    (step _ _ _ ((mul_pos (mul_pos A.grav A.h₂) A.h₃).le) (l₂ n)))
    (step _ _ _ ((mul_pos (mul_pos A.grav A.h₁) A.h₃).le) (l₃ n))

end Tidal.LongRange

end ThreeBody.Space
