module

public import ThreeBody.SpaceFlyoutCoulombImpactRefined
public import ThreeBody.SpaceFlyoutCoulombImpactOneLate
public import ThreeBody.SpaceFlyoutCoulombImpactTwoSystems

/-! # A geometry-free lower bound for the ratio of pair mass to spectator mass -/
@[expose] public section
noncomputable section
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}


def ratioOf (M : Masses) := (M.m₂+M.m₃)/M.m₁

def cap (q : ℝ) := q^2*(1+q)

lemma ratio_pos (M : Masses) : 0 < ratioOf M := div_pos (add_pos M.h₂ M.h₃) M.h₁

lemma mass_ratio (M : Masses) : M.m₁*(1+ratioOf M)=M.total := by
  have ha := M.h₁
  rw [ratioOf,Echo.total_sum]
  field_simp

lemma marker_ratio (M : Masses) :
    marker M = M.G^2*M.m₁^5 * (ratioOf M^3/(1+ratioOf M)) := by
  have ha := M.h₁
  have hp := M.total_pos
  have hh := ratio_pos M
  rw [marker,outerMass,show M.m₂+M.m₃=M.m₁*ratioOf M by
    rw [ratioOf,mul_div_cancel₀ _ ha.ne']]
  field_simp
  rw [←mass_ratio M]
  ring

lemma cap_ratio (M : Masses) :
    marker M * cap (ratioOf M) = M.G^2*(M.m₂+M.m₃)^5 := by
  have ha := M.h₁
  have hh := ratio_pos M
  rw [marker_ratio,cap]
  field_simp
  rw [ratioOf]
  field_simp

lemma cap_mono (ha : 0 < a) (hb : a < b) : cap a < cap b := by
  exact mul_lt_mul (by nlinarith : a^2 < b^2) (by linarith : 1+a ≤ 1+b)
    (by positivity) (sq_nonneg _)

theorem cap_le (M : Masses) : 288*signature M/marker M ≤ cap (ratioOf M) := by
  rw [div_le_iff₀ (Inertia.marker_pos M),mul_comm (cap _),cap_ratio]
  linarith only [Echo.pair_cap M,readable M]

theorem cap_eq (hm : M.m₂=M.m₃) : 288*signature M/marker M = cap (ratioOf M) := by
  have hb := M.h₃
  rw [div_eq_iff (Inertia.marker_pos M).ne',mul_comm (cap _),cap_ratio,sig_eq,hm,
    ←two_mul]
  field_simp
  ring

lemma ratio_le (hm : M.m₂=M.m₃)
    (hs : signature M=signature N) (he : marker M=marker N) :
    ratioOf M ≤ ratioOf N := by
  by_contra! hn
  have hh := cap_le N
  rw [←hs,←he,cap_eq hm] at hh
  exact (cap_mono (ratio_pos N) hn).not_ge hh

end Impact

end Tidal.LongRange

end ThreeBody.Space
