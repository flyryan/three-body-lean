module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxPair

/-! # Distinct unequal mass spectra for both signs of the pair contrast -/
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
open Lift
variable {side : Bool} {x : Point 11} {R₀ S₀ ℓ₀ : ℝ}

lemma fractions {i : Data} (h : ScaleFor i M R₀ ℓ) :
    M.m₁/M.total=i.h/i.g := by
  rw [←h.full,←h.single]
  have := M.grav
  have := M.total_pos
  have := h.far
  field_simp

lemma factors {i : Data} (h : ScaleFor i M R₀ ℓ) :
    ∃ c : ℝ, 0<c ∧ i.w=(M.m₂-M.m₃)*c ∧ i.r=M.m₂*M.m₃*c^2 := by
  have h₀ := add_pos M.h₂ M.h₃
  have h₁ := h.far
  have h₂ := h.close
  refine ⟨ℓ/R₀/(M.m₂+M.m₃),by positivity,?_,?_⟩
  · rw [←h.shift,left,right]
    ring
  rw [←h.mix,left,right]
  ring

/-- The two mass spectra differ even if the body labels and mass unit
are discarded. In B a single body has more than 999/1000 of the mass.
In A the spectator is strictly between 1/1000 and 1/2. Both binaries
are asymmetric, and their mass ratios lie in disjoint ranges. -/
structure Ranges (side : Bool) (M N : Masses) : Prop where
  lower : M.total < 1000*M.m₁
  upper : 2*M.m₁ < M.total
  extreme : 999*N.total < 1000*N.m₁
  pair : if side then 100000*M.m₃ < M.m₂ ∧ N.m₃ < N.m₂ ∧ N.m₂ < 2*N.m₃
    else 100000*M.m₂ < M.m₃ ∧ N.m₂ < N.m₃ ∧ N.m₃ < 2*N.m₂

lemma ratios {a b : ℝ} (ha : 0<a) (hb : 0<b) (hs : b<a)
    (hg : 100000*a*b < (a-b)^2) : 100000*b < a := by
  by_contra! h
  nlinarith only [hg,mul_le_mul_of_nonneg_right h ha.le,mul_pos (sub_pos.mpr hs) hb,
    mul_pos ha hb]

lemma comparable {a b : ℝ} (hb : 0<b) (hs : b<a)
    (hg : 2*(a-b)^2 < a*b) : a < 2*b := by
  by_contra! h
  nlinarith only [hg,mul_nonneg (sub_nonneg.mpr h) (show 0≤2*a-b by linarith)]

namespace Root
variable (r₀ : Root side x)
include r₀

lemma contrast : 100000*x 2 < (x 4)^2 ∧ 2*(x 5)^2 < x 3 := by
  have h2 := r₀.coordinates 2
  have h3 := r₀.coordinates 3
  have h4 := r₀.coordinates 4
  have h5 := r₀.coordinates 5
  cases side <;> norm_num [reached,floors,Matrix.cons_val] at h2 h3 h4 h5
  all_goals
    constructor
    · nlinarith only [h2,h4,sq_nonneg (x 4-1),sq_nonneg (x 4+1)]
    · nlinarith only [h3,h5,mul_pos (show 0 < (1:ℝ)/100+x 5 by linarith)
        (show 0 < (1:ℝ)/100-x 5 by linarith)]

lemma mass_ranges (j : ScaleFor (datumA x) M R₀ ℓ) (l : ScaleFor (datumB x) N S₀ ℓ₀) :
    Ranges side M N := by
  have s := r₀.signs
  have ha := fractions j
  have hb := fractions l
  simp only [datumA,datumB] at ha hb
  have hd : 0 < x 0 + 2/9 := by linarith only [s.single]
  rw [div_eq_div_iff M.total_pos.ne' hd.ne'] at ha
  rw [div_eq_div_iff N.total_pos.ne' hd.ne'] at hb
  have H := r₀.contrast
  obtain ⟨c,hc,ec,ec'⟩ := factors j
  obtain ⟨d,hd',ed,ed'⟩ := factors l
  simp only [datumA,datumB] at ec ec' ed ed'
  have hl : 100000*M.m₂*M.m₃ < (M.m₂-M.m₃)^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg c)
    rw [←mul_pow,←ec,mul_assoc 100000,mul_assoc,←ec']
    exact H.1
  have hr : 2*(N.m₂-N.m₃)^2 < N.m₂*N.m₃ := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg d)
    rw [mul_assoc,←mul_pow,←ed,←ed']
    exact H.2
  constructor
  · apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [ha,mul_lt_mul_of_pos_right s.first_low M.total_pos]
  · apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [ha,mul_lt_mul_of_pos_right s.first_high M.total_pos]
  · apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [hb,mul_lt_mul_of_pos_right s.second_low N.total_pos]
  have hs := s.contrast
  rw [ec,ed] at hs
  split at hs
  · rename_i hi
    have hm := sub_pos.mp (pos_of_mul_pos_left hs.1 hc.le)
    have hn := sub_pos.mp (pos_of_mul_pos_left hs.2 hd'.le)
    rw [ite_eq_left hi]
    exact ⟨ratios M.h₂ M.h₃ hm hl,hn,comparable N.h₃ hn hr⟩
  rename_i hi
  have hm : M.m₂ < M.m₃ := sub_neg.mp (neg_of_mul_neg_left hs.1 hc.le)
  have hn : N.m₂ < N.m₃ := sub_neg.mp (neg_of_mul_neg_left hs.2 hd'.le)
  rw [ite_eq_right hi]
  exact ⟨ratios M.h₃ M.h₂ hm (by linarith only [hl]),hn,
    comparable N.h₂ hn (by linarith only [hr])⟩

end Root

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
