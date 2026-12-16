module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxCircuit

/-! # Integer tests implying uniform contraction on a closed box -/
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
variable {d₀ : ℕ} (j : Plan d₀) (P₀ : Circuit d₀ d₀)

def CenterOK : Prop :=
  ∀ i, 2*cap (P₀.run j.start i) ≤ j.r

def deviation (i k : Fin d₀) (z : Duo) :=
  minus (if i=k then integer 1 else integer 0) z.slope

def ColumnOK (k : Fin d₀) : Prop :=
  ∀ i, 32*cap (deviation i k (P₀.run (j.column k) i)) ≤ den bits

instance planDec : Decidable j.Fits := by unfold Plan.Fits; infer_instance
instance centerDec : Decidable (CenterOK j P₀) := by unfold CenterOK; infer_instance
instance columnDec (k : Fin d₀) : Decidable (ColumnOK j P₀ k) := by
  unfold ColumnOK
  infer_instance

noncomputable def correction (x : Point d₀) : Point d₀ := x-P₀.run (j.move x)

lemma correction_zero (hf : j.Fits) (hc : CenterOK j P₀) :
    ‖correction j P₀ 0‖ ≤ j.radius/2 := by
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (j.radius_nonneg hf) zero_le_two)).mpr
  intro i
  simpa only [correction,Pi.sub_apply,Pi.zero_apply,zero_sub,norm_neg,Real.norm_eq_abs,
    Nat.cast_ofNat,Plan.radius] using
    small_cap (m:=2) (by decide) (P₀.center j i) (hc i)

lemma deviation_bound {i k : Fin d₀} {u : ℝ} (hk : ColumnOK j P₀ k)
    (hu : Holds bits (P₀.run (j.column k) i).slope u) :
    |(if i=k then (1:ℝ) else 0) - u| ≤ 1/32 := by
  have hn : Holds bits (if i=k then integer 1 else integer 0)
      (if i=k then (1:ℝ) else 0) := by
    split
    · simpa only [Nat.cast_one] using contains_num 1
    · exact holds_zero
  simpa only [read_den,Nat.cast_ofNat] using
    small_cap (m:=32) (by decide) (hn.sub hu) (hk i)

lemma row_bound (hd : d₀≤16) (hf : j.Fits) (hc : ∀ k, ColumnOK j P₀ k)
    {x y : Point d₀} (hx : ‖x‖≤j.radius) (hy : ‖y‖≤j.radius) (i : Fin d₀) :
    |correction j P₀ x i-correction j P₀ y i| ≤ ‖x-y‖/2 := by
  obtain ⟨a,ha,he⟩ := (P₀.trace j hf i).diff x y hx hy
  have hd' : (d₀:ℝ) ≤ 16 := by exact_mod_cast hd
  have hh : correction j P₀ x i-correction j P₀ y i =
      ∑ k, ((if i=k then 1 else 0)-a k)*(x k-y k) := by
    simp only [correction,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,
      zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,←he]
    ring
  rw [hh]
  calc
    _ ≤ ∑ k, |((if i=k then 1 else 0)-a k)*(x k-y k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d₀, 1/32 * ‖x-y‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (deviation_bound j P₀ (hc k) (ha k))
        (by simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) k)
        (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hd' (norm_nonneg (x-y))]

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
