module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownBound
public import ThreeBody.SpatialLiftConditions

/-! # The only possible branch with different energy -/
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

/-- Two possible coefficient lists at the same masses and same size.
The signs of their limiting internal energies need not be known. -/
structure Match (i j : Data) : Prop where
  first : Lift.Possible i
  second : Lift.Possible j
  size : i.I=j.I
  cusp : i.Λ=j.Λ
  all : i.g=j.g
  single : i.h=j.h
  skew : i.w=j.w
  mix : i.r=j.r
  slope : i.p=j.p
  row₆ : i.c6=j.c6
  row₈ : i.c8=j.c8
  row₁₀ : i.c10=j.c10
  row₁₃ : i.c13=j.c13

/-- When the inner energies disagree, put the positive one first. -/
structure Reflected (i j : Data) : Prop extends Match i j where
  sign : 0 < i.a
  reflected : j.a= -i.a

variable {i j : Data}

theorem Match.swap (z₀ : Match i j) : Match j i :=
  ⟨z₀.second,z₀.first,z₀.size.symm,z₀.cusp.symm,z₀.all.symm,z₀.single.symm,z₀.skew.symm,
    z₀.mix.symm,z₀.slope.symm,z₀.row₆.symm,z₀.row₈.symm,z₀.row₁₀.symm,z₀.row₁₃.symm⟩

lemma Match.same (z₀ : Match i j) (ha : i.a=j.a) : Lift.energy i=Lift.energy j := by
  have he := z₀.row₆
  unfold Data.c6 at he
  unfold Lift.energy
  rw [z₀.size,z₀.cusp,z₀.all,ha] at he ⊢
  linear_combination he/2

lemma Match.either (z₀ : Match i j) :
    Lift.energy i=Lift.energy j ∨ Reflected i j ∨ Reflected j i := by
  have he := z₀.row₈
  unfold Data.c8 at he
  rw [← z₀.cusp] at he
  have h : i.a^2=j.a^2 := by
    apply mul_left_cancel₀ z₀.first.cusp.ne'
    linarith only [he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hk|hk
  · exact Or.inl (z₀.same hk)
  rcases lt_trichotomy i.a 0 with hj|hj|hj
  · exact Or.inr (Or.inr ⟨z₀.swap,by linarith only [hj,hk],hk⟩)
  · exact Or.inl (z₀.same (by linarith only [hj,hk]))
  exact Or.inr (Or.inl ⟨z₀,hj,by linarith only [hk]⟩)

namespace Reflected

variable (z₀ : Reflected i j)
include z₀

lemma gap : i.h*(i.z^2-j.z^2)=5*i.a^3/54 := by
  have h := z₀.row₁₀
  unfold Data.c10 at h
  rw [←z₀.cusp,←z₀.single,z₀.reflected] at h
  have hh := mul_left_cancel₀ z₀.first.cusp.ne' h
  unfold second at hh
  linear_combination (35/12)*hh

lemma direction : 0 < i.z^2-j.z^2 := by
  have ha := z₀.sign
  have h : 0 < i.h*(i.z^2-j.z^2) := by rw [z₀.gap]; positivity
  exact pos_of_mul_pos_right h z₀.first.single.le

lemma off_diagonal : i.z*i.y-j.z*j.y=5/2*i.p*(i.z^2-j.z^2) := by
  have h := z₀.row₁₃
  unfold Data.c13 at h
  rw [←z₀.cusp,←z₀.single,←z₀.slope] at h
  have hp := z₀.first.single
  have hc := z₀.first.cusp
  have hn : 18*i.Λ*i.h≠0 := by positivity
  apply mul_left_cancel₀ hn
  linear_combination 91/2*h

lemma average : i.I*(j.V-i.V)=2*i.Λ*i.a := by
  have h := z₀.row₆
  unfold Data.c6 at h
  rw [←z₀.size,←z₀.cusp,←z₀.all,z₀.reflected] at h
  linear_combination -h

end Reflected

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
