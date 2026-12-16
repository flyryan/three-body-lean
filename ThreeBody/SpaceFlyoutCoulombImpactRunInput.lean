module

public import ThreeBody.SpaceFlyoutCoulombImpactRunSigns

/-! # An exact collinear launch with positive energy and nonradial middle motion -/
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
namespace Shuttle
open Ejection.Line (pt Inline)
open Horizon.PositiveTime (signedRate guard guard_safe)
variable {κ₀ σ₀ : ℝ} {u₁ u₂ v₁ v₂ : ℝ → ℝ}
def body : Masses := ⟨32,8,1,1,by norm_num,by norm_num,one_pos,one_pos⟩
def start : Triple3 := (pt (-2),pt 0,pt 1)
def kick (s : ℝ) : Triple3 := (pt 0,pt (100*s),pt 0)
def Sign (s : ℝ) := s=1 ∨ s= -1

lemma kick_flip : kick (-1) = -kick 1 := by
  ext i <;> fin_cases i <;> norm_num [kick,pt]

lemma ordinary : Sundman.ordinary start := by
  rw [ordinary_edges]
  norm_num [start,←norm_pos_iff]

lemma on_line (s : ℝ) : Inline start ∧ Inline (kick s) := by
  simp [Inline,Ejection.Frame.send,start,kick]

lemma size : body.spread start = 1320/41 := by
  norm_num [Masses.spread,Masses.relative,Masses.total,body,start,real_inner_self_eq_norm_sq]

lemma radial : body.relative start (kick s) = 50400/41*s := by
  simp only [Masses.relative,Masses.total,body,start,kick,Ejection.Line.pt_sub]
  norm_num [dot3,pt]
  ring

lemma enr (hs : Sign s) : body.energyOf start (kick s) = 1320000/41-440/3 := by
  rcases hs with rfl|rfl <;> norm_num [Masses.energyOf,Masses.spread,Masses.binding,
    Masses.relative,Masses.total,body,start,kick,real_inner_self_eq_norm_sq]

lemma forward (hs : Sign s) (H : MaximalFlight body start (kick s) D f) :
    Forward body (body.energyOf start (kick s)) D f := by
  have he : 0 ≤ body.energyOf start (kick s) := by rw [enr hs]; norm_num
  refine ⟨Ejection.journey H,?_,he⟩
  intro t ht
  have h₀ : (min 0 (signedRate t (body.relative start (kick s))))^2 <
      2*body.energyOf start (kick s)*body.spread start := by
    rw [radial,size,enr hs]
    rcases hs with rfl|rfl <;> norm_num [signedRate,show 0 ≤ t from ht]
  have hb := Sundman.kappa_pos body
  apply (guard_safe ordinary he h₀ ?_).reached ordinary H
  rw [Horizon.PositiveTime.guard]
  exact le_add_of_nonneg_right (by positivity)

end Shuttle

end Impact

end Tidal.LongRange

end ThreeBody.Space
