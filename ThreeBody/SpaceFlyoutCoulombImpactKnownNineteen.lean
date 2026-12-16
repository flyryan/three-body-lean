module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownCovers
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeExact

/-! # A fixed mass list requiring exactly order nineteen. -/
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

open Locator Program.ProofBox.Cluster

/-- The two intervals use only mass ratios. -/
structure Middle (M : Masses) : Prop where
  lobe : curvature M ∈ Icc (84/10) (85/10)
  tail : offset M ∈ Icc (15/100) (16/100)

structure Far (M : Masses) : Prop where
  lobe : curvature M ∈ Icc (84/10) (85/10)
  tail : offset M ∈ Icc (135/1000) (136/1000)

lemma offset_formula (M : Masses) : offset M = 11*(M.m₂+M.m₃)/M.m₁ := by
  unfold offset weight Masses.total
  have h := M.h₁.ne'
  field_simp
  ring

lemma large_first (h : offset M ≤ 1) : M.m₂≤M.m₁ ∧ M.m₃≤M.m₁ := by
  rw [offset_formula,div_le_iff₀ M.h₁] at h
  constructor <;> linarith only [h,M.h₂,M.h₃]

lemma split_contains (h : a ∈ Icc (84/10:ℝ) (85/10)) : splitBand.contains a := by
  norm_num [splitBand,Band.contains,Band.unit]
  constructor <;> linarith only [h.1,h.2]

lemma Middle.contains (h : Middle M) : slowBand.contains (offset M) := by
  norm_num [slowBand,Band.contains,Band.unit]
  constructor <;> linarith only [h.tail.1,h.tail.2]

lemma Far.contains (h : Far M) : fastBand.contains (offset M) := by
  norm_num [fastBand,Band.contains,Band.unit]
  constructor <;> linarith only [h.tail.1,h.tail.2]

theorem Middle.upper (h : Middle M) : Suffices M 18 := by
  obtain ⟨ha,hb⟩ := large_first (h.tail.2.trans (by norm_num))
  rw [first_mass ha hb (by decide) (by decide)]
  exact not_admitted (split_contains h.lobe) h.contains le_rfl box18

theorem Far.upper (h : Far M) : Suffices M 19 := by
  obtain ⟨ha,hb⟩ := large_first (h.tail.2.trans (by norm_num))
  rw [first_mass ha hb (by decide) (by decide)]
  exact not_admitted (split_contains h.lobe) h.contains (by decide) box19

lemma shares (h : 59*M.m₂=41*M.m₃) : curvature M=2743/324 := by
  have h₀ : 0<M.m₂+M.m₃ := add_pos M.h₂ M.h₃
  have h₁ : left M=41/100 := (div_eq_iff h₀.ne').mpr (by linarith only [h])
  have h₂ : right M=59/100 := (div_eq_iff h₀.ne').mpr (by linarith only [h])
  norm_num [curvature,contrast,h₁,h₂]

lemma far_ratios (h : Slope.Ratios M) : Far M := by
  constructor
  · norm_num [shares h.share]
  rw [offset_formula,mem_Icc,le_div_iff₀ M.h₁,div_le_iff₀ M.h₁]
  constructor <;> linarith only [h.band.1,h.band.2,M.h₂,M.h₃]

/-- Nineteen can be the least order for an entire mass list, even
when the slope is unknown and stationary contacts are allowed. -/
theorem cutoff_nineteen (G : ℝ) (hG : 0<G) :
    ∃ M : Masses, M.G=G ∧ Slope.Ratios M ∧ ∀ n, Suffices M n ↔ 19≤n := by
  obtain ⟨M,hg,hr,hb⟩ := Slope.exactly_nineteen G hG
  obtain ⟨_,_,_,_,_,_,_,j,h,_,hk⟩ := hb.exists
  refine ⟨M,hg,hr,fun n => ⟨?_,Suffices.raise (far_ratios hr).upper⟩⟩
  exact fun hs => (hk n).1.mp (hs j.first.maximal (mem_univ _) h.hit)

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
