module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeDomain

/-! # Verifying the two ranges of unlabelled mass proportions -/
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
namespace Program
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
namespace Free

open Lift
variable {side : Bool} {x : Point 12} {R₀ S₀ ℓ₀ : ℝ}

namespace Root

theorem ranges (r₀ : Root side x)
    (j : ScaleFor (datumA x) M R₀ ℓ) (l : ScaleFor (datumB x) N S₀ ℓ₀) :
    Ranges side M N := by
  have e1 : M.total=M.m₁+M.m₂+M.m₃ := rfl
  have e2 : N.total=N.m₁+N.m₂+N.m₃ := rfl
  have ea := contrast_first j r₀.balances.2.2.1
  change x 4*(M.m₂+M.m₃)=M.m₂-M.m₃ at ea
  have hn := r₀.second_pair l
  have h0 := r₀.coordinates 0
  have h1 := r₀.coordinates 1
  have h4 := r₀.coordinates 4
  have h11 := r₀.coordinates 11
  have ha : 0 < (datumA x).g := by
    change 0 < x 0+2/9
    linarith only [r₀.signs.single]
  have hb : 0 < (datumB x).g := r₀.signs.outside.trans r₀.signs.apart
  have weightN : N.total/5<N.m₁ ∧ 3*N.m₁<2*N.total := by
    have hL : 1/5*x 11<x 1 := by
      cases side <;> norm_num [reached,floors,Matrix.cons_val] at h1 h11 <;> linarith only [h1,h11]
    have hU : x 1<2/3*x 11 := by
      cases side <;> norm_num [reached,floors,Matrix.cons_val] at h1 h11 <;> linarith only [h1,h11]
    have h := share_bounds l hb hL hU
    constructor <;> linarith only [h]
  have moderate : Moderate N := by
    unfold Moderate
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hn,e2,weightN,N.h₁,N.h₃]
  have smaller : 3*N.m₁ < 2*N.total ∧ 3*N.m₂ < 2*N.total ∧ 3*N.m₃ < 2*N.total := by
    exact ⟨weightN.2,by linarith only [hn,e2,weightN],by linarith only [hn,e2,weightN]⟩
  cases side <;> norm_num [reached,floors,Matrix.cons_val] at h0 h1 h4 h11
  · have h := share_bounds j (u:=3/4) (v:=77/100) ha
      (by simp only [datumA];linarith only [h0])
      (by simp only [datumA];linarith only [h0])
    have hq := share_bounds l (u:=3/5) (v:=2/3) hb
      (by simp only [datumB];linarith only [h1,h11])
      (by simp only [datumB];linarith only [h1,h11])
    have hj := mul_lt_mul_of_pos_right (show x 4<11/100 by linarith only [h4]) (add_pos M.h₂ M.h₃)
    have hi : M.m₃<M.m₂ := sub_pos.mp (ea ▸ mul_pos
      (show 0 < x 4 by linarith only [h4]) (add_pos M.h₂ M.h₃))
    have hm : Moderate M := by
      unfold Moderate
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hi,ea,hj,e1,h,M.h₁]
    exact ⟨moderate,smaller,Or.inl (by linarith only [h]),
      by simpa only [Bool.false_eq_true,ite_false] using
        (show Moderate M ∧ M.m₃<M.m₂ ∧ M.m₂<M.m₁ ∧ N.m₃<N.m₂ ∧ N.m₂<N.m₁ from
          ⟨hm,hi,by linarith only [e1,M.h₃,h],hn.1,by linarith only [hq,e2,N.h₃]⟩)⟩
  have h := share_bounds j (u:=1/200000) (v:=1/100000) ha
    (by simp only [datumA];linarith only [h0])
    (by simp only [datumA];linarith only [h0])
  have hq := share_bounds l (u:=1/5) (v:=23/100) hb
    (by simp only [datumB];linarith only [h1,h11])
    (by simp only [datumB];linarith only [h1,h11])
  have hj := mul_lt_mul_of_pos_right (show 999998/1000000 < x 4 by linarith only [h4])
    (add_pos M.h₂ M.h₃)
  have hg : M.m₃<M.m₁ := by linarith only [ea,hj,h,e1,M.h₁]
  refine ⟨moderate,smaller,Or.inr (by linarith only [hg,e1,h,M.h₁]),?_⟩
  simp only [ite_true]
  exact ⟨by linarith only [h],hg,by linarith only [hg,e1,h,M.h₁],
    by linarith only [hn,hq,e2,N.h₁],hn.1⟩

end Root

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
