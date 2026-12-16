module

public import ThreeBody.SpaceFlyoutCoulombImpactDouble

/-! # A mass-independent linear inversion at a repeated collision signature -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
/-- One observation. All inputs except the time and scalar curve may be unknown. -/
structure Sample (p : ℝ → ℝ) (τ η e ω ι : ℝ) : Prop where
  positive : 0 < p τ
  sharp : 0 < η
  data : ∃ β, Features τ η β (sensor p) ∧ datum p τ β = prediction e ω ι (p τ)

/-- Three observations with pairwise distinct inertia levels. -/
structure Three (p : ℝ → ℝ) (s t u η e ω ι : ℝ) : Prop where
  left : Sample p s η e ω ι
  mid : Sample p t η e ω ι
  right : Sample p u η e ω ι
  lm : p s ≠ p t
  lr : p s ≠ p u
  mr : p t ≠ p u

lemma Sample.transport (j : Sample p τ η e ω ι) (he : p =ᶠ[𝓝 τ] q) :
    Sample q τ η e ω ι := by
  obtain ⟨β,hb,hp⟩ := j.data
  refine ⟨he.eq_of_nhds ▸ j.positive,j.sharp,β,
    hb.convert ((sensor_agrees he).filter_mono nhdsWithin_le_nhds),?_⟩
  rwa [datum,←he.eq_of_nhds,←he.deriv.eq_of_nhds,←datum]

lemma Sample.compare (j : Sample p τ η e ω ι) (k : Sample p τ β e' μ ε) :
    η=β ∧ prediction e ω ι (p τ)=prediction e' μ ε (p τ) := by
  obtain ⟨α,ha,hp⟩ := j.data
  obtain ⟨b,hb,hq⟩ := k.data
  obtain ⟨he,rfl⟩ := ha.unique hb
  exact ⟨he,hp.symm.trans hq⟩

lemma distinct_root (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) : √a ≠ √b := by
  intro h
  exact hne <| by rw [←Real.sq_sqrt ha.le,h,Real.sq_sqrt hb.le]

lemma secant (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (h : prediction e ω ι a=prediction e' μ ε a)
    (k : prediction e ω ι b=prediction e' μ ε b) :
    18*(e-e')*(√a+√b)+8*(ω-μ)=0 := by
  unfold prediction at h k
  apply mul_left_cancel₀ (sub_ne_zero.mpr (distinct_root ha hb hne))
  linear_combination h - k + 18*(e-e')*(Real.sq_sqrt ha.le) - 18*(e-e')*(Real.sq_sqrt hb.le)

theorem Three.unique (j : Three p s t u η e ω ι) (k : Three p s t u β e' μ ε) :
    η=β ∧ e=e' ∧ ω=μ ∧ ι=ε := by
  obtain ⟨he,h₀⟩ := j.left.compare k.left
  have h₁ := secant j.left.positive j.mid.positive j.lm h₀ (j.mid.compare k.mid).2
  have h₂ := secant j.left.positive j.right.positive j.lr h₀ (j.right.compare k.right).2
  have ha : e=e' := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr (distinct_root j.mid.positive j.right.positive j.mr))
    linarith only [h₁,h₂]
  subst e'
  have hw : ω=μ := by linarith only [h₁]
  subst μ
  exact ⟨he,rfl,rfl,add_left_cancel h₀⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
