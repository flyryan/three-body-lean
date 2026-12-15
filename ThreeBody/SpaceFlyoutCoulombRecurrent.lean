module

public import ThreeBody.SpaceFlyoutCoulombLine

/-! # Classification of arbitrarily late pair contacts during bounded-pair escape -/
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
/-- In physical time the inner pair lies on one directed ray.
The exterior vector stays on its line, or in the orthogonal plane
with equal inner masses. -/
def SymmetricEnd (M : Masses) (f : ℝ → Triple3) : Prop :=
  ∃ d : E, ‖d‖ = 1 ∧ (∀ᶠ t in atTop, pair (f t) = lengthAt f t • d) ∧
    ((∀ᶠ t in atTop, moment d (jacobi M f t) = 0) ∨
      (M.m₂=M.m₃ ∧ ∀ᶠ t in atTop, ⟪jacobi M f t,d⟫ = 0))

lemma SymmetricEnd.fixed (h : SymmetricEnd M f) : FixedLine f := by
  obtain ⟨d,hd,hx,_⟩ := h
  refine ⟨d,hd,?_⟩
  filter_upwards [hx] with t ht
  rw [ht,Average.area_right,moment_self,smul_zero]

lemma Frame.symmetric (g : Frame M f) (ha : Aligned M g.W g.B g.d) : SymmetricEnd M f := by
  refine ⟨g.d,g.unit,?_⟩
  rcases ha with ⟨hw,hb⟩|⟨he,hw,hb⟩
  · obtain ⟨h₁,h₂⟩ := eventually_and.mp (g.parallel_line hw hb)
    exact ⟨h₁,Or.inl h₂⟩
  obtain ⟨h₁,h₂⟩ := eventually_and.mp (g.normal_plane he hw hb)
  exact ⟨h₁,Or.inr ⟨he,h₂⟩⟩

theorem Frame.recurring_iff (g : Frame M f) :
    Contacts f ↔ Aligned M g.W g.B g.d :=
  ⟨g.aligned,fun ha => contacts_of_head_on g.journey g.tail.outcome
    ((g.symmetric ha).fixed.head_on g.law g.tail.outcome)⟩

theorem recurrent_iff (H : Ejection.Journey M e D f) (h : Outcome D f) :
    Contacts f ↔ SymmetricEnd M f := by
  constructor
  · intro hc
    obtain ⟨g,_,_,ha⟩ := contact_geometry H h hc
    exact g.symmetric ha
  exact fun hs => contacts_of_head_on H h (hs.fixed.head_on H.toFlight h)

theorem fixed_iff (H : Ejection.Journey M e D f) (h : Outcome D f) :
    Contacts f ↔ FixedLine f :=
  ⟨fun hc => ((recurrent_iff H h).mp hc).fixed,
    fun ha => contacts_of_head_on H h (ha.head_on H.toFlight h)⟩

theorem spin_iff (H : Ejection.Journey M e D f) (h : Outcome D f) :
    Contacts f ↔ ∀ᶠ t in atTop, BoundedPair.turn f t = 0 :=
  ⟨fun hc => ((fixed_iff H h).mp hc).head_on H.toFlight h,contacts_of_head_on H h⟩

theorem eventually_apart (H : Ejection.Journey M e D f) (h : Outcome D f)
    (hn : ¬SymmetricEnd M f) : ∀ᶠ t in atTop, Sundman.ordinary (f t) := by
  have ht : ∀ᶠ t in atTop, lengthAt f t ≠ 0 :=
    not_frequently.mp (mt (recurrent_iff H h).mp hn)
  filter_upwards [Average.apart h,ht] with t hp he
  exact Ejection.outside_regular hp.2 (lt_of_le_of_ne (norm_nonneg _) he.symm)

end Tidal.LongRange

end ThreeBody.Space
