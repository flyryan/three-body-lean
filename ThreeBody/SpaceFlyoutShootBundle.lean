module

public import ThreeBody.SpaceFlyoutShootTarget

/-! # A continuous sheet of regularized releases indexed by a metric space -/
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
namespace Bundle

variable {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Testing continuity on arbitrary real parameter selections that
are continuous at zero. The selections need not be continuous elsewhere. -/
lemma at_zero {u : X} {F : X → Y}
    (h : ∀ a : ℝ → X, a 0 = u → ContinuousAt a 0 → ContinuousAt (F ∘ a) 0) :
    ContinuousAt F u := by
  rw [Metric.continuousAt_iff]
  by_contra! hh
  obtain ⟨ε,he,hg⟩ := hh
  have ha (d : ℝ) : ∃ x, dist x u ≤ |d| ∧ (d = 0 → x = u) ∧
      (d ≠ 0 → ε ≤ dist (F x) (F u)) := by
    by_cases hd : d = 0
    · exact ⟨u,by simp [hd]⟩
    obtain ⟨x,hx,hy⟩ := hg _ (abs_pos.mpr hd)
    exact ⟨x,hx.le,fun hp => (hd hp).elim,fun _ => hy⟩
  choose a ha₁ ha₂ ha₃ using ha
  have hz := ha₂ 0 rfl
  have hc : ContinuousAt a 0 := by
    rw [Metric.continuousAt_iff,hz]
    exact fun δ hd => ⟨δ,hd,fun {x} hx => (ha₁ x).trans_lt (by simpa [Real.dist_eq] using hx)⟩
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (h a hz hc) ε he
  have hn := hδ (show dist (δ/2) (0:ℝ) < δ by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith)
  simp only [Function.comp_apply,hz] at hn
  exact hn.not_ge (ha₃ _ (by positivity))

/-- Two conclusions with the same parameter, requiring only a
continuous input at the point of interest. -/
lemma variation {A : X → ℝ} {Z : X → ℝ → Phase} {u : X} (h : ∀ x, Run M (A x) (Z x))
    (he : ContinuousAt A u) (hz : ContinuousAt (fun x => Z x 0) u) (hs : 0 ≤ s) :
    ContinuousAt (fun x => Z x s) u ∧ ContinuousAt (fun x => clock M (A x) (Z x) s) u := by
  have hp (a : ℝ → X) (ha : a 0 = u) (hc : ContinuousAt a 0) :=
    advance_cont (M:=M) (z:=fun t => Z (a t)) (e:=fun t => A (a t)) (u:=0)
      (Eventually.of_forall fun t => h (a t)) ((ha.symm ▸ he : ContinuousAt A (a 0)).comp hc)
      ((ha.symm ▸ hz : ContinuousAt (fun x => Z x 0) (a 0)).comp hc) s hs
  exact ⟨at_zero fun a ha hc => (hp a ha hc).1,at_zero fun a ha hc => (hp a ha hc).2⟩

end Bundle

/-- A continuous choice of initial phase and energy. -/
structure Bundle (X : Type) [PseudoMetricSpace X] (M : Masses) (Q : Triple3) (V : X → Triple3) where
  row : ∀ u, Launch M Q (fun _ => V u)
  initial : Continuous (fun u => (row u).state 0 0)
  energy : Continuous (fun u => M.energyOf Q (V u))

theorem bundle_exists {X : Type} [PseudoMetricSpace X] {V : X → Triple3}
    (M : Masses) (ho : Sundman.ordinary Q) (hc : Continuous V) :
    Nonempty (Bundle X M Q V) := by
  have hr (u : X) := ((preferred_covers ho).ready M (V u)).run
  choose z hz hp using hr
  have h₀ : (fun u => z u 0) = fun u => prepare M Q (V u) (preferred Q) := funext hp
  refine ⟨⟨fun u => ⟨fun _ => z u,ho,fun _ => hz u,continuous_const,continuous_const⟩,?_,?_⟩⟩
  · change Continuous (fun u => z u 0)
    rw [h₀]
    exact (prepare_cont M Q _).comp hc
  unfold Masses.energyOf Masses.spread Masses.relative
  simp only [real_inner_self_eq_norm_sq]
  fun_prop

end Shooting
end Tidal

end ThreeBody.Space
