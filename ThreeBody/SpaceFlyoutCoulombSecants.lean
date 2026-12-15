module

public import ThreeBody.SpaceFlyoutCoulombCadence

/-! # A comparison principle for a bounded signal with a lower curvature bound -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
/-- A lower bound on acceleration in finite-difference form.
No second derivative is needed at isolated binary contacts. -/
structure Bent (p q : ℝ → ℝ) (a s t : ℝ) : Prop where
  tangent : ∀ u ∈ Icc s t, HasDerivAt p (q u) u
  change : ∀ i j, s ≤ i → i ≤ j → j ≤ t → a*(j-i) ≤ q j-q i

lemma Bent.sub (h₁ : Bent p p₀ a s t)
    (h₂ : Bent (fun u => -q u) (fun u => -q₀ u) b s t) :
    Bent (fun u => p u-q u) (fun u => p₀ u-q₀ u) (a+b) s t := by
  constructor
  · intro u hu
    exact (h₁.tangent _ hu).add (h₂.tangent _ hu)
  intro i j hi hij hj
  linarith only [h₁.change i j hi hij hj,h₂.change i j hi hij hj]

lemma Bent.right (h : Bent p q a s t) (hi : s ≤ u) (hj : u ≤ t) :
    p u + q u*(t-u) + a*(t-u)^2/2 ≤ p t := by
  let g (v : ℝ) := p v - q u*(v-u) - a*(v-u)^2/2
  have hm : g u ≤ g t := by
    apply increase hj
    intro v hv
    have hd := (hasDerivAt_id' v).sub_const u
    refine ⟨_,((h.tangent _ ⟨hi.trans hv.1,hv.2⟩).sub (hd.const_mul (q u))).sub
      (((hd.pow 2).const_mul a).div_const 2),?_⟩
    norm_num
    linarith only [h.change u v hi hv.1 hv.2]
  simp only [g,sub_self,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_div] at hm
  linarith only [hm]

lemma Bent.left (h : Bent p q a s t) (hi : s ≤ u) (hj : u ≤ t) :
    p u + q u*(s-u) + a*(s-u)^2/2 ≤ p s := by
  let g (v : ℝ) := q u*(v-u) + a*(v-u)^2/2 - p v
  have hm : g s ≤ g u := by
    apply increase hi
    intro v hv
    have hd := (hasDerivAt_id' v).sub_const u
    refine ⟨_,((hd.const_mul (q u)).add (((hd.pow 2).const_mul a).div_const 2)).sub
      (h.tangent _ ⟨hv.1,hv.2.trans hj⟩),?_⟩
    norm_num
    linarith only [h.change v u hv.1 hv.2 hj]
  simp only [g,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hm
  linarith only [hm]

theorem Bent.midpoint (hb : Bent p q a s (s+2*h)) (hh : 0 < h) :
    a*h^2 ≤ p (s+2*h) + p s - 2*p (s+h) := by
  have hi : s ≤ s+h := by linarith
  have hj : s+h ≤ s+2*h := by linarith
  linarith only [hb.left hi hj,hb.right hi hj]

lemma Bent.across (h : Bent p q a s t) (ht : s ≤ t) :
    p s + q s*(t-s) + a*(t-s)^2/2 ≤ p t ∧
    p t + q t*(s-t) + a*(s-t)^2/2 ≤ p s :=
  ⟨h.right le_rfl ht,h.left ht le_rfl⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space
