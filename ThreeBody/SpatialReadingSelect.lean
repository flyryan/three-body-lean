module

public import ThreeBody.SpatialReadingTerms

/-! # Exact dependence on the order of the measured series -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
variable {q : ℝ → ℝ} {α β γ δ ε : ℝ} {A₁ A₂ : Imprint} {r₁ r₂ v₁ v₂ : ℝ}

namespace Compare

lemma select {z : ℝ → ℝ} (hn : n≤9)
    (hp : Tendsto p (𝓝[≠] 0) (𝓝 a)) (ha : a≠0)
    (hq : Tendsto q (𝓝[≠] 0) (𝓝 b)) (hb : b≠0) (hz : Lead 9 z c) :
    Lead n (fun u : ℝ =>
      α*u^2*p u + (β*u^4*q u^2 + (γ*u^5*p u +
        (δ*u^6*q u + (ε*u^8*(1:ℝ)+z u))))) 0 ↔
    (2≤n → α=0) ∧ (4≤n → β=0) ∧ (5≤n → γ=0) ∧
    (6≤n → δ=0) ∧ (8≤n → ε=0) ∧ (9≤n → c=0) := by
  have h₈ := combine (shift_term 8 ε (tendsto_const_nhds (x:=(1:ℝ)))) hz (by decide)
  have h₆ := combine (shift_term 6 δ hq) h₈ (by decide)
  have h₅ := combine (shift_term 5 γ hp) h₆ (by decide)
  have h₄ := combine (shift_term 4 β (hq.pow 2)) h₅ (by decide)
  rw [split_term α hp ha h₄ (by decide : 2<4),
    split_term β (hq.pow 2) (pow_ne_zero _ hb) h₅ (by decide : 4<5),
    split_term γ hp ha h₆ (by decide : 5<6),
    split_term δ hq hb h₈ (by decide : 6<8),
    split_term ε tendsto_const_nhds one_ne_zero hz (by decide : 8<9),last_term hn hz]

lemma read_until (hn : n≤9)
    (hp : Inclination A₁ r₁ v₁ p s) (hq : Inclination A₂ r₂ v₂ q t)
    (he : A₁.residue=A₂.residue) (he' : a^3=A₁.residue) (ha : a≠0) :
    Lead n (fun u => sample p s u-sample q t u) 0 ↔
    (2≤n → A₁.finite=A₂.finite) ∧ (4≤n → A₁.even=A₂.even) ∧
    (5≤n → A₁.odd=A₂.odd) ∧ (6≤n → A₁.stretch=A₂.stretch) ∧
    (8≤n → r₁=r₂) ∧ (9≤n → v₁=v₂) := by
  have h := limit_from_cube (a:=a) (he'.symm ▸ (sample_cube p s).mp hp.2.2.residue)
  have k := limit_from_cube (a:=a) ((he'.trans he).symm ▸ (sample_cube q t).mp hq.2.2.residue)
  have hm := slope_limit (signal_limit A₁ h) (signal_limit A₂ k) ha he'
  have ht : 3*a^3≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  rw [←weighed hm ht]
  have hd := funext (fun u => differential he r₁ r₂ s t u p q)
  rw [hd,select hn hm ht (signal_limit A₂ k) ha
    ((residual_limit hp ha h).sub (residual_limit hq ha k))]
  simp only [sub_eq_zero,mul_left_inj' ha]

end Compare

end ThreeBody.Space.Tidal.LongRange.Impact
