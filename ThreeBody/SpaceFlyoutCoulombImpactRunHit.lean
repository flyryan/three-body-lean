module

public import ThreeBody.SpaceFlyoutCoulombImpactRunAway

/-! # A collision within one fiftieth of the initial epoch -/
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
namespace Shot
variable (j : Shot s D f)
include j

lemma stop : ∃ t ∈ Ioc (0:ℝ) (1/50), test (f t) ≤ 0 ∧
    ∀ u ∈ Ico 0 t, ok (f u) := by
  have h : ∃ t ∈ Icc (0:ℝ) (1/50), test (f t) ≤ 0 := by
    by_contra! hn
    have hgood : ∀ t ∈ Icc (0:ℝ) (1/50), ok (f t) := fun _ ht => test_ok.mp (hn _ ht)
    have hd := j.span (by norm_num) hgood
    have ha := j.tilt (by norm_num) hgood
    obtain ⟨hb,hc⟩ := hgood _ (right_mem_Icc.mpr (by norm_num))
    rw [lin] at ha
    rcases j.sign with rfl|rfl <;> linarith only [hd,ha,hb,hc]
  obtain ⟨t,ht,hb,hp⟩ := first_bad
    (continuous_test.comp_continuousOn (j.cont (1/50))) (by
      rw [Function.comp_apply,j.path.position]
      exact test_ok.mpr ok_start) h
  exact ⟨t,ht,hb,fun _ hu => test_ok.mp (hp _ hu)⟩

lemma boundary (ht : 0 < t) (h : ∀ u ∈ Ico 0 t, ok (f u)) :
    0 ≤ ab (f t) ∧ 0 ≤ bc (f t) ∧ ab (f t)+bc (f t) ≤ 3 ∧
    300*t ≤ lin s (-2*s) (f t) := by
  have hi : ∀ᶠ u in 𝓝[<] t, u ∈ Ico 0 t := Ico_mem_nhdsLT ht
  have hc := (j.physical ht.le).cont
  have h₁ : Tendsto (fun u => ab (f u)) (𝓝[<] t) (𝓝 (ab (f t))) :=
    (continuous_ab.continuousAt.comp hc).continuousWithinAt
  have h₂ : Tendsto (fun u => bc (f u)) (𝓝[<] t) (𝓝 (bc (f t))) :=
    (continuous_bc.continuousAt.comp hc).continuousWithinAt
  refine ⟨ge_of_tendsto h₁ (hi.mono fun _ hu => (h _ hu).1.le),
    ge_of_tendsto h₂ (hi.mono fun _ hu => (h _ hu).2.le),le_of_tendsto (h₁.add h₂) ?_,?_⟩
  · exact hi.mono fun _ hu => j.span hu.1 fun v hv => h v ⟨hv.1,hv.2.trans_lt hu.2⟩
  have hl : Tendsto (fun u : ℝ => 300*u) (𝓝[<] t) (𝓝 (300*t)) :=
    (continuousAt_const.mul continuousAt_id).continuousWithinAt
  have hr : Tendsto (fun u => lin s (-2*s) (f u)) (𝓝[<] t) (𝓝 (lin s (-2*s) (f t))) :=
    ((continuous_lin _ _).continuousAt.comp hc).continuousWithinAt
  exact le_of_tendsto_of_tendsto hl hr <| hi.mono fun _ hu =>
    j.tilt hu.1 fun v hv => h v ⟨hv.1,hv.2.trans_lt hu.2⟩

end Shot

end Shuttle

end Impact

end Tidal.LongRange

end ThreeBody.Space
