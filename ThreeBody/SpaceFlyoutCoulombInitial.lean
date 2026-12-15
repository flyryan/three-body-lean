module

public import ThreeBody.SpaceFlyoutCoulombCheck

/-! # Exact initial-position and velocity criterion on the bounded-pair escape branch -/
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

lemma AxialState.scale (h : AxialState M d P) (a : ℝ) : AxialState M (a • d) P := by
  simp only [AxialState,moment_scale,h.1,h.2,smul_zero,and_self]

lemma PlaneState.scale (h : PlaneState M d P) (a : ℝ) : PlaneState M (a • d) P := by
  simp only [PlaneState,moment_scale,real_inner_smul_right,h.1,h.2,smul_zero,mul_zero,and_self]

theorem finite_iff (ho : Sundman.ordinary Q) :
    State M Q V ↔ RepeatTest M Q V := by
  rw [along_iff]
  constructor
  · rintro ⟨d,hd,⟨hQ,hV⟩|⟨hm,hQ,hV⟩⟩
    · have he := collinear hd hQ.1
      rw [he]
      exact Or.inl ⟨hQ.scale _,hV.scale _⟩
    have he := collinear hd hQ.1
    rw [he]
    exact Or.inr ⟨hm,hQ.scale _,hV.scale _⟩
  have hp : 0 < ‖pair Q‖ := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  intro h
  refine ⟨‖pair Q‖⁻¹ • pair Q,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  rcases h with ⟨hQ,hV⟩|⟨hm,hQ,hV⟩
  · exact Or.inl ⟨hQ.scale _,hV.scale _⟩
  exact Or.inr ⟨hm,hQ.scale _,hV.scale _⟩

theorem at_snapshot (H : Ejection.Journey M e D f) (h : Outcome D f)
    (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    (∃ᶠ s in atTop, (f s).2.2 = (f s).2.1) ↔ RepeatTest M (f t) (deriv f t) := by
  have hh := (snapshot_iff H h ht ho).trans (finite_iff ho)
  simpa only [Contacts,lengthAt,Detection.innerRadius,pair,norm_eq_zero,sub_eq_zero] using hh

theorem initial (H : MaximalFlight M Q V D f) (h : Outcome D f)
    (ho : Sundman.ordinary Q) :
    Contacts f ↔ RepeatTest M Q V := by
  have hc : Sundman.ordinary (f 0) := H.position.symm ▸ ho
  have hh := (snapshot_iff (Ejection.journey H) h H.flight.origin hc).trans (finite_iff hc)
  rwa [H.position,H.velocity.deriv] at hh

theorem initial_apart (H : MaximalFlight M Q V D f) (h : Outcome D f)
    (ho : Sundman.ordinary Q) (hn : ¬RepeatTest M Q V) :
    ∀ᶠ t in atTop, Sundman.ordinary (f t) :=
  eventually_apart (Ejection.journey H) h
    (mt ((recurrent_iff (Ejection.journey H) h).mpr) (mt (initial H h ho).mp hn))

end Tidal.LongRange

end ThreeBody.Space
