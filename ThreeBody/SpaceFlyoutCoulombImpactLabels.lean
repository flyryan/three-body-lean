module

public import ThreeBody.SpaceFlyoutCoulombImpactBalance

/-! # The pole identifies which mass lies outside the colliding pair -/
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
open Inertia (Listed marker)

/-- Entries are the masses of the excluded body. Equal masses need no tie break. -/
def Excluded (M : Masses) (f : ℝ → Triple3) (τ a : ℝ) : Prop :=
  ((f τ).2.1 = (f τ).2.2 ∧ a=M.m₁) ∨ ((f τ).2.2 = (f τ).1 ∧ a=M.m₂) ∨
  ((f τ).1 = (f τ).2.1 ∧ a=M.m₃)

lemma hit_iff : ¬ Sundman.ordinary (f τ) ↔ ∃ a, Excluded M f τ a := by
  rw [ordinary_edges]
  simp only [ne_eq,sub_eq_zero]
  constructor
  · intro h
    by_cases h₁ : (f τ).2.1=(f τ).1
    · exact ⟨_,Or.inr (Or.inr ⟨h₁.symm,rfl⟩)⟩
    by_cases h₂ : (f τ).2.2=(f τ).2.1
    · exact ⟨_,Or.inl ⟨h₂.symm,rfl⟩⟩
    exact ⟨_,Or.inr (Or.inl ⟨(by by_contra hz; exact h ⟨h₁,h₂,Ne.symm hz⟩),rfl⟩)⟩
  rintro ⟨a,⟨h,_⟩|⟨h,_⟩|⟨h,_⟩⟩ ⟨h₁,h₂,h₃⟩
  · exact h₂ h.symm
  · exact h₃ h.symm
  exact h₁ h.symm

lemma sig_transform (M : Masses) :
    Channel.signature M = (729/8)*signature M := by
  rw [Inertia.signature_eq,sig_eq]
  ring

lemma sig_label (h : Listed M N) : signature M=signature N ↔ M.m₁=N.m₁ := by
  rw [←h.signature_label,sig_transform,sig_transform,
    mul_right_inj' (by norm_num : (729/8:ℝ) ≠ 0)]

lemma Site.no_velocity (j : Site M e D f τ) : ¬ DifferentiableAt ℝ f τ := by
  intro hv
  have hh := (((pair_deriv hv.hasDerivAt).tendsto_slope.norm.pow 2).mul
    j.length_zero).mul j.arc.first_clock
  rw [mul_zero,zero_mul] at hh
  apply (zero_ne_one : (0:ℝ) ≠ 1)
  refine tendsto_nhds_unique hh ?_
  apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
  filter_upwards [j.vicinity,eventually_mem_nhdsWithin] with t ht he
  have hd : t-τ ≠ 0 := sub_ne_zero.mpr he
  have hr := ht.2.2.2
  rw [slope_def_module,show pair (f τ)=0 from norm_eq_zero.mp j.zero,sub_zero,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
  change 1= ((t-τ)^2)⁻¹ * (lengthAt f t)^2 * lengthAt f t * _
  field_simp

lemma collision_gap (hx : (f τ).2.1=(f τ).2.2) : lengthAt f τ = 0 :=
  norm_eq_zero.mpr (sub_eq_zero.mpr hx.symm)

lemma regular_start (H : MaximalFlight M Q V D f) : Sundman.ordinary (f 0) := by
  by_contra he
  obtain ⟨_,⟨h,_⟩|⟨h,_⟩|⟨h,_⟩⟩ := (hit_iff (M:=M)).mp he
  · exact (Site.mk H.flight H.flight.origin (collision_gap h)).no_velocity H.velocity.differentiableAt
  · have h₁ := cycle_maximal H
    exact (Site.mk h₁.flight h₁.flight.origin (collision_gap h)).no_velocity h₁.velocity.differentiableAt
  have h₂ := cycle_maximal (cycle_maximal H)
  exact (Site.mk h₂.flight h₂.flight.origin (collision_gap h)).no_velocity h₂.velocity.differentiableAt

end Impact

end Tidal.LongRange

end ThreeBody.Space
