module

public import ThreeBody.SpaceFlyoutSlopeTotal

/-! # Conservation on the ordinary forward solution -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Inclined
open BoundedPair (binding binding_pos)
open Flyout (left right)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

lemma vector_eq {x y : E} (h : ∀ v w, ⟪x,moment v w⟫ = ⟪y,moment v w⟫) : x = y := by
  have h₁ := h normal pole
  have h₂ := h pole base
  have h₃ := h base normal
  simp [dot3,moment,pole,normal,base] at h₁ h₂ h₃
  ext i;fin_cases i <;> simp [h₁,h₂,h₃]

lemma total_zero (M : Masses) (P Z : Triple3) :
    total M P Z = 0 ↔ ∀ u w, M.angular P Z u w = 0 := by
  constructor
  · intro ht u w
    rw [angular_vector,ht,inner_zero_left]
  intro ha
  exact vector_eq (fun v w => by rw [←angular_vector,ha,inner_zero_left])

namespace Approach
variable (g : Approach M e h Q V D f)
include g

lemma conserved (ht : 0 ≤ t) (u w : E) :
    M.angular (f t) (deriv f t) u w = M.angular Q V u w := by
  obtain ⟨F,hf⟩ := M.exists_euler
  let J := fun s => M.angular (f s) (deriv f s) u w
  have hj (s : ℝ) (hs : 0 ≤ s) : HasDerivAt J 0 s := by
    obtain ⟨_,hd,he⟩ := g.equations s hs
    have hv := F.project_deriv hd
    have ha := F.project_deriv he
    rw [M.project_accel hf] at ha
    have hn : Dynamics F.frame 0 1 (massColumns F f (deriv f)) s := by
      refine ⟨Variational.safe_zero (Sundman.regular_columns F (g.ordinary s hs)),hv.fst,hv.snd,?_,?_⟩
      · rw [F.frame.matrix_zero]; exact ha.fst
      rw [F.frame.matrix_zero]; exact ha.snd
    exact (hn.angular u w).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => M.angular_eq hf f (deriv f) u w _)
  have hi : J t = J 0 := by
    have hb := increase (p₀:=J) ht (fun s hs => ⟨0,hj _ hs.1,le_rfl⟩)
    have hc := increase (p₀:=fun s => -J s) ht
      (fun s hs => ⟨_,(hj _ hs.1).neg,by norm_num⟩)
    exact le_antisymm (neg_le_neg_iff.mp hc) hb
  simpa only [J,g.motion.position,g.motion.velocity.deriv] using hi

lemma fixed_total (ht : 0 ≤ t) :
    total M (f t) (deriv f t) = total M Q V :=
  vector_eq (fun u w => by rw [←angular_vector,←angular_vector,g.conserved ht])

/-- A prescribed nonzero total spin excludes total collapse also in
the past. The no-contact conclusion concerns the future. -/
lemma both (hj : total M Q V ≠ 0) : D = univ := by
  rw [Ne,total_zero] at hj
  push Not at hj
  obtain ⟨u,w,hw⟩ := hj
  exact g.motion.all u w hw

end Approach

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
