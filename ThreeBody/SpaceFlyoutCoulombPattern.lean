module

public import ThreeBody.SpaceFlyoutCoulombFixedSpaces

/-! # Global fixed axes for all recurrent contacts of a bounded escaping pair -/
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
open Flyout (left right)
variable {j : ℝ → Triple3} {Z : Triple3}
open Isosceles
open Ejection.Frame (send)
variable {A : Triple3 → Triple3} {C : Triple3 → Prop}

def Pattern (M : Masses) (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  ∃ d : E, ‖d‖ = 1 ∧
    ((∀ t ∈ D, AxialState M d (f t)) ∨
      (M.m₂ = M.m₃ ∧ ∀ t ∈ D, PlaneState M d (f t)))

def State (M : Masses) (Q V : Triple3) : Prop :=
  ∃ d : E, ‖d‖ = 1 ∧
    ((AxialState M d Q ∧ AxialState M d V) ∨
      (M.m₂ = M.m₃ ∧ PlaneState M d Q ∧ PlaneState M d V))

lemma State.persists (h : State M (f t) (deriv f t)) (H : Flight M e D f)
    (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    Pattern M D f := by
  obtain ⟨d,hd,⟨hx,hv⟩|⟨he,hx,hv⟩⟩ := h
  · exact ⟨d,hd,Or.inl ((axial_reflection M hd).preserve H ht ho hx hv)⟩
  exact ⟨d,hd,Or.inr ⟨he,(normal_reflection hd he).preserve H ht ho hx hv⟩⟩

lemma Pattern.state (h : Pattern M D f) (H : Flight M e D f)
    (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    State M (f t) (deriv f t) := by
  obtain ⟨d,hd,hx|⟨he,hx⟩⟩ := h
  · exact ⟨d,hd,Or.inl ⟨hx _ ht,(axial_reflection M hd).tangent H ht ho hx⟩⟩
  exact ⟨d,hd,Or.inr ⟨he,hx _ ht,(normal_reflection hd he).tangent H ht ho hx⟩⟩

lemma SymmetricEnd.all (h : SymmetricEnd M f) (H : Flight M e D f)
    (hi : Outcome D f) : Pattern M D f := by
  have ht : ∀ᶠ t in atTop, t ∈ D := (Average.apart hi).mono fun _ hx => hx.1
  obtain ⟨d,hd,hh,hm⟩ := h
  have hx : ∀ᶠ t in atTop, moment d (pair (f t)) = 0 := by
    filter_upwards [hh] with t hh
    rw [hh,Average.area_right,moment_self,smul_zero]
  refine ⟨d,hd,?_⟩
  rcases hm with hm|⟨he,hm⟩
  · exact Or.inl ((axial_reflection M hd).extend H ht (hx.and hm))
  exact Or.inr ⟨he,(normal_reflection hd he).extend H ht (hx.and hm)⟩

lemma Pattern.fixed (h : Pattern M D f) (hi : Outcome D f) : FixedLine f := by
  obtain ⟨d,hd,hp⟩ := h
  refine ⟨d,hd,?_⟩
  filter_upwards [Average.apart hi] with t ht
  rcases hp with hh|⟨_,hh⟩ <;> exact (hh t ht.1).1

theorem global_iff (H : Ejection.Journey M e D f) (h : Outcome D f) :
    Contacts f ↔ Pattern M D f :=
  ⟨fun hc => ((recurrent_iff H h).mp hc).all H.toFlight h,
    fun hp => (fixed_iff H h).mpr (hp.fixed h)⟩

theorem snapshot_iff (H : Ejection.Journey M e D f) (h : Outcome D f)
    (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    Contacts f ↔ State M (f t) (deriv f t) :=
  (global_iff H h).trans ⟨fun hp => hp.state H.toFlight ht ho,
    fun hs => hs.persists H.toFlight ht ho⟩

end Tidal.LongRange

end ThreeBody.Space
