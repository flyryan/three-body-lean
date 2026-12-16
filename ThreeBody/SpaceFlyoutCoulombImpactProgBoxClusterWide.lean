module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxRoot

/-! # An arbitrary-dimensional test for simultaneous interval certificates -/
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
namespace Cluster

/-- Componentwise test for any positive matrix dimension.
Each entry of the deviation is allowed magnitude 1/(2d). -/
def Checked {d : ℕ} (j : Plan d) (P₀ : Circuit d d) (k : Fin d) : Prop :=
  ∀ i, (((2*d:ℕ):ℤ))*cap (deviation i k (P₀.run (j.column k) i)) ≤ den bits

instance checkedDec {d : ℕ} (j : Plan d) (P₀ : Circuit d d) (k : Fin d) :
    Decidable (Checked j P₀ k) := by
  unfold Checked
  infer_instance

section
variable {d₀ : ℕ} (j : Plan d₀) (P₀ : Circuit d₀ d₀)
lemma deviation_bound {i k : Fin d₀} {u : ℝ} (hk : Checked j P₀ k)
    (hu : Holds bits (P₀.run (j.column k) i).slope u) :
    |(if i=k then (1:ℝ) else 0) - u| ≤ 1/(2*d₀) := by
  have hn : Holds bits (if i=k then integer 1 else integer 0)
      (if i=k then (1:ℝ) else 0) := by
    split
    · simpa only [Nat.cast_one] using contains_num 1
    · exact holds_zero
  have hd : 0<d₀ := Nat.zero_lt_of_lt k.isLt
  simpa only [read_den,Nat.cast_mul,Nat.cast_ofNat] using
    small_cap (m:=2*d₀) (by omega) (hn.sub hu) (hk i)

lemma row_bound (hf : j.Fits) (hc : ∀ k, Checked j P₀ k)
    {x y : Point d₀} (hx : ‖x‖≤j.radius) (hy : ‖y‖≤j.radius) (i : Fin d₀) :
    |correction j P₀ x i-correction j P₀ y i| ≤ ‖x-y‖/2 := by
  obtain ⟨a,ha,he⟩ := (P₀.trace j hf i).diff x y hx hy
  have hd' : (0:ℝ)<d₀ := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hh : correction j P₀ x i-correction j P₀ y i =
      ∑ k, ((if i=k then 1 else 0)-a k)*(x k-y k) := by
    simp only [correction,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,
      zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,←he]
    ring
  rw [hh]
  calc
    _ ≤ ∑ k, |((if i=k then 1 else 0)-a k)*(x k-y k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d₀, 1/(2*d₀) * ‖x-y‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (deviation_bound j P₀ (hc k) (ha k))
        (by simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) k)
        (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply le_of_eq
      field_simp

end

open scoped NNReal
variable {d₀ : ℕ} {j : Plan d₀} {P₀ : Circuit d₀ d₀}

theorem correction_bound (hf : j.Fits) (hc : ∀ k, Checked j P₀ k)
    {x y : Point d₀} (hx : ‖x‖ ≤ j.radius) (hy : ‖y‖ ≤ j.radius) :
    ‖correction j P₀ x - correction j P₀ y‖ ≤ ‖x-y‖/2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simpa only [Pi.sub_apply,Real.norm_eq_abs] using row_bound j P₀ hf hc hx hy i

/-- The preconditioner acts on the input. A fixed point therefore solves
the original system even without any invertibility assumption on the matrix. -/
theorem solve (hf : j.Fits) (hr : CenterOK j P₀)
    (hc : ∀ k, Checked j P₀ k) :
    ∃ u : Point d₀, (∀ i, Holds bits (j.region i) (u i)) ∧ ∀ i, P₀.run u i=0 := by
  let S := Metric.closedBall (0:Point d₀) j.radius
  have hm {x : Point d₀} : x∈S ↔ ‖x‖≤j.radius := by
    simp only [S,Metric.mem_closedBall,dist_zero_right]
  have h₀ : (0:Point d₀)∈S := Metric.mem_closedBall_self (j.radius_nonneg hf)
  have hself : MapsTo (correction j P₀) S S := by
    intro x hx
    have hb := correction_bound hf hc (hm.mp hx) (hm.mp h₀)
    rw [sub_zero] at hb
    apply hm.mpr
    calc
      _ ≤ ‖correction j P₀ x - correction j P₀ 0‖ + ‖correction j P₀ 0‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ _ := by linarith only [hb,hm.mp hx,correction_zero j P₀ hf hr]
  have hC : ContractingWith (1/2) (hself.restrict (correction j P₀) S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (correction j P₀ x.val) (correction j P₀ y.val) ≤
      (((1/2:ℝ≥0)):ℝ) * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,one_div,
      inv_mul_eq_div]
    exact correction_bound hf hc (hm.mp x.property) (hm.mp y.property)
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hself hC h₀ (edist_ne_top _ _)
  refine ⟨j.move x,j.inside hf x (hm.mp hx),?_⟩
  change x-P₀.run (j.move x) = x at hfix
  intro i
  exact congrFun (sub_eq_self.mp hfix) i

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
