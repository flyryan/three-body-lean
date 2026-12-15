module

public import ThreeBody.SpaceFlyoutStepsResult
public import ThreeBody.SpaceFlyoutPeriCounts

/-! # Quantitative approach to the late gap from the small side -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
open Slow Depth Tidal.Shooting.Steps
open Tidal.BoundedPair (lengthAt)
open Tidal.Shooting.Tilt (mass initial)
variable {φ : ℝ → ℝ} {d k p t : ℝ} {n m : ℕ} {g : Curve φ}
  {D : Set ℝ} {f : ℝ → Triple3} {τ : ℕ → ℝ}

/-- The opposite launch interval to Depth.Window. This branch permits
a finite collision. Every global minimum is attained in finite time. -/
structure Above (g : Curve φ) (d k : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1/256
  close : |(k-g.tuned)-2*d| ≤ d/64

namespace Above
variable (a : Above g d k)
include a

lemma span : 127/64*d ≤ k-g.tuned ∧ k-g.tuned ≤ 129/64*d := by
  constructor <;> linarith only [(abs_le.mp a.close).1,(abs_le.mp a.close).2]

lemma beyond : g.tuned < k := by linarith only [a.pos,a.span.1]

lemma permitted : |k| ≤ 1/100 := by
  have h := g.chosen (Classical.choice (g.pull g.result.1))
  obtain ⟨hl,hu⟩ := abs_le.mp h.tiny_k
  rw [abs_le]
  constructor <;> linarith only [hl,hu,a.beyond,a.span.2,a.small]

lemma limit (h : Report g k D f τ) :
    24/25*d^2 < liminf (lengthAt f) atTop ∧
      liminf (lengthAt f) atTop < 26/25*d^2 := by
  have hd := a.pos
  obtain ⟨_,_,hl,hu⟩ := h.late
  exact ⟨by linarith only [hl,pow_le_pow_left₀ (by positivity) a.span.1 2,sq_pos_of_pos hd],
    by linarith only [hu,pow_le_pow_left₀ (sub_pos.mpr a.beyond).le a.span.2 2,sq_pos_of_pos hd]⟩

lemma behind (hn : 61 ≤ d*((n:ℝ)+1)^2) : g.contact n < k := by
  have hm : g.contact n - g.tuned ≤ 120/61*d := by
    apply (g.residual_radius n).trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn]
  linarith only [hm,a.span.1,a.pos]

lemma thereafter (h : Report g k D f τ) (hn : 61 ≤ d*((n:ℝ)+1)^2) (hm : n < m) :
    lengthAt f (τ n) < lengthAt f (τ m) :=
  (h.compare n m hm).1.mpr ((after_cut g hm).trans_lt
    ((interlace g n).2.trans (a.behind hn)))

lemma closest (h : Report g k D f τ) (hn : 61 ≤ d*((n:ℝ)+1)^2)
    (ht : Hit f t) : t ≤ 6*((n:ℝ)+1) := by
  obtain ⟨m,rfl,hj⟩ := (h.exact _).mp ht
  have hm : m ≤ n := by
    by_contra! hm
    cases m with
    | zero => omega
    | succ l =>
      exact ((hj.2 l rfl).trans ((descending g).antitone
        (show n ≤ l by omega))).not_gt ((interlace g n).2.trans (a.behind hn))
  exact (h.dates m).2.trans (by gcongr)

lemma late (h : Report g k D f τ) (hn : 30720 ≤ d*((n:ℝ)+1)^2) :
    24/25*d^2 < lengthAt f (τ n) ∧ lengthAt f (τ n) < 26/25*d^2 := by
  have hh : g.contact n - g.tuned ≤ d/256 := by
    apply (g.residual_radius n).trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [hn]
  have hu : k-g.contact n ≤ 129/64*d :=
    by linarith only [a.span.2, g.above n]
  have hl : 507/256*d ≤ k-g.contact n := by linarith only [a.span.1, hh]
  have hd := a.pos
  constructor
  · linarith only [(h.depths n).1,pow_le_pow_left₀ (by positivity) hl 2,sq_pos_of_pos hd]
  linarith only [(h.depths n).2,pow_le_pow_left₀ (by linarith only [hd,hl]) hu 2,sq_pos_of_pos hd]

end Above

end Tidal.Shooting.Reduce

end ThreeBody.Space
