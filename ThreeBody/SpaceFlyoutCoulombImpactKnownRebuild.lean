module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownEncode

/-! # Both sign choices recover every coordinate -/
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

namespace Reflected

variable {i j : Data} (z₀ : Reflected i j)

lemma plus (i j : Data) : (encode i j).u+(encode i j).v=i.z := by
  simp only [encode,meanZ,halfZ]
  ring

lemma minus (i j : Data) : (encode i j).u-(encode i j).v=j.z := by
  simp only [encode,meanZ,halfZ]
  ring

include z₀

lemma skew_eq : (encode i j).skew=i.w := by
  have hp := z₀.sign.ne'
  have hn := z₀.vne
  change i.w*halfZ i j/i.a*i.a/halfZ i j=i.w
  rw [div_mul_cancel₀ _ hp,mul_div_cancel_right₀ _ hn]

lemma read_positive : (encode i j).atSign 1=i := by
  unfold Frame.atSign
  rw [one_mul,plus,minus,one_mul,z₀.speed_plus,one_mul,z₀.balanced,z₀.third,z₀.total,
    z₀.skew_eq,z₀.mixed]
  change (⟨i.I,i.Λ,i.z,i.p,5/2*i.p*i.z+hidden i j*j.z,i.V,i.a,i.g,i.h,i.w,i.r⟩ : Data)=_
  rw [z₀.first_y]

lemma read_negative : (encode i j).atSign (-1)=j := by
  unfold Frame.atSign
  rw [neg_one_mul,←sub_eq_add_neg,minus,sub_neg_eq_add,plus,neg_one_mul,neg_mul,
      neg_mul,sub_neg_eq_add,z₀.speed_minus,neg_one_mul,z₀.balanced,z₀.third,z₀.total,
      z₀.skew_eq,z₀.mixed]
  change (⟨i.I,i.Λ,j.z,i.p,5/2*i.p*j.z+hidden i j*i.z,j.V,-i.a,i.g,i.h,i.w,i.r⟩ : Data)=_
  rw [z₀.second_y,z₀.size,z₀.cusp,z₀.slope,←z₀.reflected,z₀.all,z₀.single,z₀.skew,z₀.mix]

lemma angular :
    4*(encode i j).sqU*(encode i j).sqV≤(1-(encode i j).sqU-(encode i j).sqV)^2 := by
  have h := mul_nonneg (sub_nonneg.mpr z₀.first.cosine) (sub_nonneg.mpr z₀.second.cosine)
  simp only [Frame.sqU,Frame.sqV,encode,meanZ,halfZ]
  linarith only [h]

lemma sum : (encode i j).sqU+(encode i j).sqV≤1 := by
  simp only [Frame.sqU,Frame.sqV,encode,meanZ,halfZ]
  linarith only [z₀.first.cosine,z₀.second.cosine]

end Reflected

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
