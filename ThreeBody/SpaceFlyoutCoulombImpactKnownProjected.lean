module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownAlign

/-! # An exact two-sign projection test using no radicals. -/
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

namespace Locator
namespace Ledger
variable {d₀ : Frame} {k : ℝ}
variable (l : Ledger d₀ k r t) (j : d₀.Valid) (j₀ : Room k r t) (hk : 0<k)
include l j j₀ hk

theorem both (b : ℝ) :
    Values k r t (d₀.tau*b^2) ↔
      Lift.Possible ((d₀.move b).atSign 1) ∧ Lift.Possible ((d₀.move b).atSign (-1)) := by
  have hn : d₀.sqU+d₀.sqV<1/36 := by rw [l.center,l.spread]; exact j₀.narrow
  have hs : 0<quotient k r t*d₀.tau := mul_pos j₀.spread j.tpos
  have hc := sign_pair (slack k r t (d₀.tau*b^2)) (d₀.bill*quotient k r t)
  have hd := sign_pair (gramEven k r t (d₀.tau*b^2)) (d₀.u*d₀.v*gramOdd k r t (d₀.tau*b^2))
  have he : (d₀.u*d₀.v)^2=meanSq k r t*diffSq k r t := by
    rw [mul_pow,←l.center,←l.spread]; rfl
  rw [l.squared j,←l.change_speed j j₀ hk,←l.change_speed j j₀ hk,
    mul_nonneg_iff_of_pos_left hs,mul_nonneg_iff_of_pos_left hs] at hc
  rw [mul_pow,he,←l.change_gram j j₀ hk b 1 (by norm_num),
    ←l.change_gram j j₀ hk b (-1) (by norm_num),
    mul_nonneg_iff_of_pos_left hs,mul_nonneg_iff_of_pos_left hs] at hd
  have hpos := pair_test (b:=b) j hn (by norm_num : (1:ℝ)^2=1)
  have hneg := pair_test (b:=b) j hn (by norm_num : (-1:ℝ)^2=1)
  dsimp only at hpos hneg
  rw [hpos,hneg]
  constructor
  · intro h
    obtain ⟨h₀,h₁⟩ := hc.mp ⟨h.speed,h.swing⟩
    obtain ⟨h₂,h₃⟩ := hd.mp ⟨h.gram,h.projection⟩
    exact ⟨⟨h₀,h₂⟩,h₁,h₃⟩
  rintro ⟨⟨h₀,h₂⟩,h₁,h₃⟩
  obtain ⟨h₄,h₅⟩ := hc.mpr ⟨h₀,h₁⟩
  obtain ⟨h₆,h₇⟩ := hd.mpr ⟨h₂,h₃⟩
  exact ⟨h₄,h₅,h₆,h₇⟩

theorem moved (h : d₀.Fits M) (b : ℝ) (hz : Values k r t (d₀.tau*b^2)) :
    (d₀.move b).Fits M := by
  obtain ⟨h₁,h₂⟩ := (l.both j j₀ hk b).mp hz
  obtain ⟨R,L,c₀⟩ := h.scale
  refine ⟨⟨j.size,j.plus,j.mix,j.body,j.total,?_,j.angle,j.bound,j.gravity⟩,h₁,h₂,
    R,L,c₀.far,c₀.close,c₀.weight,c₀.cusp,c₀.full,c₀.single,c₀.cube,c₀.shift,c₀.mix⟩
  have he : 0≤(d₀.move b).L/d₀.tau-1*d₀.G*d₀.mixing*d₀.A :=
    (sq_nonneg _).trans h₁.speed
  have hp := one_pos.trans j.total
  have hm := j.mix_pos
  have ha := j.plus
  have hh := (le_div_iff₀ j.tpos).mp (sub_nonneg.mp he)
  exact le_trans (by have := j.tpos; positivity) hh

end Ledger
end Locator

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
