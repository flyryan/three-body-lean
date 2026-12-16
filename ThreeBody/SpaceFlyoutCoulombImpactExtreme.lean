module

public import ThreeBody.SpaceFlyoutCoulombImpactOneRecord

/-! # The aspect recorded at every sufficiently late recurrent impact -/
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
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}


lemma straight_aspect (hy : 0 < ‖y‖) (hd : ‖d‖=1)
    (hm : moment d y = 0) : aspect y d=2 := by
  have hs := moment_norm d y
  rw [hm,norm_zero,hd,real_inner_comm y d] at hs
  have hc : ⟪y,d⟫^2=‖y‖^2 := by linarith only [hs]
  rw [aspect,hc,mul_div_cancel_right₀ _ (pow_ne_zero _ hy.ne')]
  norm_num

lemma normal_aspect (h : ⟪y,d⟫=0) : aspect y d= -1 := by
  simp [aspect,h]

/-- On either symmetric branch the same unit ray and the same aspect
apply at all sufficiently late contacts. -/
theorem eventually_aspect (H : MaximalFlight M Q V D f)
    (ho : Outcome D f) (hc : Contacts f) :
    ∃ d a, (a=2 ∨ (M.m₂=M.m₃ ∧ a= -1)) ∧
      ∀ᶠ t in atTop, lengthAt f t = 0 →
        Sight M (M.energyOf Q V) D f t d ∧ aspect (jacobi M f t) d=a := by
  obtain ⟨d,hd,hx,he⟩ := (recurrent_iff (Ejection.journey H) ho).mp hc
  obtain ⟨T,hT⟩ := eventually_atTop.mp hx
  have hs : ∀ᶠ t in atTop, lengthAt f t=0 → Sight M (M.energyOf Q V) D f t d := by
    filter_upwards [eventually_gt_atTop T,Average.apart ho] with t ht hp
    intro hz
    have j := Site.mk H.flight hp.1 hz
    refine ⟨j,hd,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht),j.arc.gap] with u hu hg
    rw [hT u (le_of_lt hu),inv_smul_smul₀ hg.ne']
  rcases he with hm|⟨ha,hm⟩
  · refine ⟨d,2,Or.inl rfl,?_⟩
    filter_upwards [hs,hm] with t ht hv
    exact fun hz => ⟨ht hz,straight_aspect (ht hz).radius_pos hd hv⟩
  refine ⟨d,-1,Or.inr ⟨ha,rfl⟩,?_⟩
  filter_upwards [hs,hm] with t ht hv
  exact fun hz => ⟨ht hz,normal_aspect hv⟩

theorem recurrent_record (H : MaximalFlight M Q V D f)
    (ho : Outcome D f) (hc : Contacts f) :
    ∀ᶠ t in atTop, lengthAt f t=0 →
      ∃ a, (a=2 ∨ (M.m₂=M.m₃ ∧ a= -1)) ∧
        Fingerprint (inertiaAt M f) t M (M.energyOf Q V)
          (internal M (M.energyOf Q V) f t) (spinSquare M Q V) a := by
  obtain ⟨d,a,ha,he⟩ := eventually_aspect H ho hc
  filter_upwards [he] with t ht
  intro hz
  obtain ⟨j,rfl⟩ := ht hz
  exact ⟨_,ha,j.fingerprint H⟩

theorem recurrent_rigid (H : MaximalFlight M Q V D f) (ho : Outcome D f)
    (hc : Contacts f) (hm : M.m₂=M.m₃) :
    ∀ᶠ t in atTop, lengthAt f t=0 →
      ∃ a, Rigid (inertiaAt M f) t M (M.energyOf Q V)
        (internal M (M.energyOf Q V) f t) (spinSquare M Q V) a := by
  filter_upwards [recurrent_record H ho hc,late H ho] with t ht hl
  intro hz
  obtain ⟨a,ha,j⟩ := ht hz
  exact ⟨a,j,(hl hz).2.1,hm,ha.imp_right And.right,Or.inl (Or.inl (hl hz).2.2)⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
