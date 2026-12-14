module

public import ThreeBody.SpaceNewtonBurrauTest

/-! # A terminal state and simultaneous lower distance bound on the complete prefix. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Burrau
open Search Enclosures
variable {L : Law} {δ γ d₀ : ℚ} {B₀ B₁ B₂ : Box} {g : Panel} {gs : List Panel}

variable {M₀ : Masses} (hl : L.Matches M₀) (hn : Tight.Nearby L δ M)
  (H : MaximalFlight M Q V D F)

include hl hn H in
theorem prefix_ok (hb : At B₀ D F)
    (hs : gs.foldlM (step L δ γ) B₀ = some B₁) :
    At B₁ D F ∧ ((B₀.time:ℝ) ≠ B₁.time → ∀ t ∈ uIcc (B₀.time:ℝ) (B₁.time:ℝ),
      t ∈ D ∧ Apart (F t) γ) := by
  induction gs generalizing B₀ with
  | nil =>
    change some B₀ = some B₁ at hs
    cases hs
    exact ⟨hb,fun h => (h rfl).elim⟩
  | cons g gs ih =>
    rw [List.foldlM_cons] at hs
    obtain ⟨v,hg,hw⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hmin,hc,rfl⟩ := step_ok hg
    have hr := ih (hc.next hl hn H hb) hw
    refine ⟨hr.1,?_⟩
    intro _ t ht
    apply Tight.onward _ hr.2 ht
    intro u hu
    obtain ⟨x,hx,rfl⟩ := on_span hu
    have hs' := hc.here hl hn H hb hx
    exact ⟨hs'.1,hs'.2.1.weaken (by exact_mod_cast hmin)⟩

include hl hn H in
theorem accept_ok (hb : At B₀ D F) (ha : accept L δ γ B₀ B₂ gs = true)
    (hneq : B₀.time ≠ B₂.time) :
    At B₂ D F ∧ ∀ t ∈ uIcc (B₀.time:ℝ) (B₂.time:ℝ), t ∈ D ∧ Apart (F t) γ := by
  unfold accept at ha
  split at ha
  · contradiction
  rename_i b he
  obtain ⟨h₁,h₂⟩ := prefix_ok hl hn H hb he
  have h₃ := (of_decide_eq_true ha).1
  rw [h₃] at h₂
  exact ⟨fits_ok h₁ ha,h₂ (by exact_mod_cast hneq)⟩

theorem orbit (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 0) D F)
    (ha : test gs = true) :
    (∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Apart (F t) (1/2500)) ∧ Holds terminal F := by
  have he := accept_ok model_ok nearby H (at_launch H) ha (by change (0:ℚ) ≠ 72; norm_num)
  refine ⟨?_,he.1.close⟩
  have hh := he.2
  change ∀ t ∈ uIcc ((0:ℚ):ℝ) ((72:ℚ):ℝ), t ∈ D ∧ Apart (F t) ((1/2500:ℚ):ℝ) at hh
  simpa only [Rat.cast_zero,Rat.cast_ofNat,Rat.cast_div,Rat.cast_one,
    uIcc_of_le (by norm_num : (0:ℝ) ≤ 72)] using hh

end Burrau

end Newton

end ThreeBody.Space
