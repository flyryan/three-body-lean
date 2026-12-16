module

public import ThreeBody.SpaceFlyoutCoulombImpactBearings

/-! # The two possible bearings at observed late collisions -/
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

open Ejection.Frame (send)
variable {O : E ≃ₗᵢ[ℝ] E} {z' : ℝ → Phase}

lemma near_late {P : ℝ → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∀ᶠ t in atTop, ∀ᶠ u in 𝓝 t, P u := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop T] with t ht
  filter_upwards [lt_mem_nhds ht] with u hu using hT _ (le_of_lt hu)

lemma eventual_bearing (H : MaximalFlight M Q V D f)
    (ho : Outcome D f) (hc : Contacts f) :
    ∀ᶠ t in atTop, ∀ {d : E}, Sight M (M.energyOf Q V) D f t d → Bearing M f t d := by
  obtain ⟨d₀,hd,hx,he⟩ := (recurrent_iff (Ejection.journey H) ho).mp hc
  have hg : ∀ᶠ t in atTop, (∀ᶠ u in 𝓝 t, moment d₀ (jacobi M f u)=0) ∨
      (M.m₂=M.m₃ ∧ ∀ᶠ u in 𝓝 t, ⟪jacobi M f u,d₀⟫=0) := by
    rcases he with h|⟨hp,h⟩
    · exact (near_late h).mono fun _ hu => Or.inl hu
    exact (near_late h).mono fun _ hu => Or.inr ⟨hp,hu⟩
  filter_upwards [near_late hx,hg] with t ht hg
  intro d j
  have heq : d=d₀ := by
    apply tendsto_nhds_unique j.ray
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds ht,j.arc.gap] with u hu hv
    rw [hu,inv_smul_smul₀ hv.ne']
  subst d
  rcases hg with hy|⟨hm,hy⟩
  · exact Or.inl (j.signed ht hy)
  exact Or.inr ⟨hm,j.normal hy⟩

lemma Directed.aspect_eq (h : Directed M f t d a) (j : Sight M e D f t d) :
    aspect (jacobi M f t) d=2 := by
  apply straight_aspect j.radius_pos j.unit
  have he := h.self_of_nhds.2
  rw [he]
  simp [moment]
  exact ⟨by ring,by ring,by ring⟩

lemma Directed.projection (h : Directed M f t d a) (hd : ‖d‖=1) :
    ⟪jacobi M f t,d⟫=a*‖jacobi M f t‖ := by
  conv_lhs => rw [h.self_of_nhds.2]
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hd]
  ring

end Impact

end Tidal.LongRange

end ThreeBody.Space
