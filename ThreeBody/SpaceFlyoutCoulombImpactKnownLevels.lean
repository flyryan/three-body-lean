module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownNormal
public import ThreeBody.SpaceFlyoutCoulombImpactKnownSymmetric

/-! # An exact finite list of equations for reflected contacts -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Resolution

namespace Frame

/-- The remaining scalar equalities for coincidence through n, for
16 ≤ n ≤ 19. The other rows are built into the coordinates. -/
structure Levels (d₀ : Frame) (n : ℕ) : Prop where
  r12 : d₀.eq12=0
  r14 : d₀.eq14=0
  r15 : d₀.eq15=0
  r16 : d₀.eq16=0
  r17 : 17≤n → d₀.eq17=0
  r18 : 18≤n → d₀.eq18=0
  r19 : 19≤n → d₀.eq19=0

variable {d₀ : Frame}

/-- The energy difference is strictly positive for every admissible frame. -/
lemma separated (j : d₀.Valid) :
    Lift.energy (d₀.atSign 1) - Lift.energy (d₀.atSign (-1)) = d₀.cusp*d₀.A/9 ∧
    0<d₀.cusp*d₀.A/9 := by
  refine ⟨?_,div_pos (mul_pos j.cusp_pos j.plus) (by norm_num)⟩
  simp only [Lift.energy,atSign,cusp]
  ring

theorem level_necessary (j : d₀.Valid) (hn : 16≤n)
    (he : ∀ k≤n, (d₀.atSign 1).coefficient k=(d₀.atSign (-1)).coefficient k) :
    d₀.Levels n :=
  ⟨vanishes12 j (he 12 (by omega)),vanishes14 j (he 14 (by omega)),
    vanishes15 j (he 15 (by omega)),vanishes16 j (he 16 hn),
    fun h => vanishes17 j (he 17 h),fun h => vanishes18 j (he 18 h),
    fun h => vanishes19 j (he 19 h)⟩

lemma lower_rows (j : d₀.Valid) (hn : n≤13) (hne : n≠12) :
    (d₀.atSign 1).coefficient n=(d₀.atSign (-1)).coefficient n := by
  have hu := j.une
  have hv := j.vne
  interval_cases n <;> first | rfl | contradiction |
    (simp only [Data.coefficient,atSign,Data.c6,Data.c8,Data.c10,Data.c13,second,cusp,
      singleMass]; first | ring1 | (field_simp; ring))

theorem level_sufficient (j : d₀.Valid) (h : d₀.Levels n) (hn : n≤19) :
    ∀ k≤n, (d₀.atSign 1).coefficient k=(d₀.atSign (-1)).coefficient k := by
  intro k hk
  have hu := j.une
  have hv := j.vne
  by_cases h₁ : k=12
  · subst k
    have h₀ := diff12 j
    rw [h.r12,mul_zero] at h₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (by norm_num))
  by_cases h₂ : k≤13
  · exact lower_rows j h₂ h₁
  have h₃ : 14≤k := by omega
  have h₄ : k≤19 := by omega
  interval_cases k
  · have h₀ := diff14 j
    rw [h.r14,mul_zero] at h₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (by positivity))
  · have h₀ := diff15 j
    rw [h.r15,mul_zero] at h₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (by norm_num))
  · have h₀ := diff16 j
    rw [h.r16,mul_zero] at h₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (by positivity))
  · have h₀ := diff17 j
    rw [h.r17 hk,mul_zero] at h₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (by positivity))
  · have h₀ := diff18 j
    rw [h.r18 hk,mul_zero] at h₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (by positivity))
  · have h₀ := diff19 j
    rw [h.r19 hk,mul_zero] at h₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (by positivity))

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
