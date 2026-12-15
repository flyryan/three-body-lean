module

public import ThreeBody.SpaceFlyoutCoulombQuartic

/-! # The eighth-power minimum law and the remaining symmetry alternatives -/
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
open RadialPhase (lenz reaction response Leg Close instant)
open Scattering (Decay Tracks)
open Flyout (left right)
open Average (secant)
variable {l : Filter ℝ} {k : ℝ}

variable (g : Frame M f)

lemma Frame.journey : Ejection.Journey M g.e g.D f := by
  refine ⟨g.law,?_⟩
  rintro ⟨b,hb⟩
  obtain ⟨t,ht⟩ := exists_gt (max b g.T)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ht
  exact (h₁.not_ge (hb (g.inside h₂.le))).elim

theorem Frame.eighth (ho : ⟪g.W,g.d⟫ = 0)
    (hz : projected M g.axis g.B g.d = 0) :
    TightFloor f (fun t => t^8 * lengthAt f t) (depth₈ M g.axis g.W) := by
  have hs : AtApproach f 4 (fourth g) := fun _ hl hr => g.spin_fourth ho hz hl hr
  have hh := hs.sharp g.toClock (by decide)
  rw [fourth_eq g hz,depth₈_eq M _ ho g.unit] at hh
  exact hh

theorem Frame.eighth_avoids (ho : ⟪g.W,g.d⟫ = 0)
    (hz : projected M g.axis g.B g.d = 0) (hne : M.m₂ ≠ M.m₃) :
    ∀ᶠ t in atTop, 0 < lengthAt f t :=
  (g.eighth ho hz).avoids ((depth₈_pos M g.axis_pos g.speed).mpr hne)

def Aligned (M : Masses) (W B d : E) : Prop :=
  (moment d W = 0 ∧ moment d B = 0) ∨
  (M.m₂ = M.m₃ ∧ ⟪W,d⟫ = 0 ∧ ⟪B,d⟫ = 0)

theorem Frame.aligned (hc : Contacts f) : Aligned M g.W g.B g.d := by
  rcases g.ray.balanced g.journey g.tail.outcome hc with hh|⟨ho,hz⟩
  · exact Or.inl hh
  have he : M.m₂ = M.m₃ := by_contra fun hn => hc.excludes (g.eighth_avoids ho hz hn)
  refine Or.inr ⟨he,ho,?_⟩
  simpa only [projected,(imbalance M).mpr he,sub_self,mul_zero,zero_mul,add_zero] using hz

theorem contact_geometry (H : Ejection.Journey M e D f) (h : Outcome D f) (hc : Contacts f) :
    ∃ g : Frame M f, g.e = e ∧ g.D = D ∧ Aligned M g.W g.B g.d := by
  obtain ⟨g,he,hd⟩ := frame H h (hc.singular M D)
  exact ⟨g,he,hd,g.aligned hc⟩

end Tidal.LongRange

end ThreeBody.Space
