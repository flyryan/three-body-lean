module

public import ThreeBody.SpaceNewtonDecodeLimit
public import ThreeBody.SpaceNewtonRibbonCuts
public import ThreeBody.EscapeControl

/-! # Uniform dependence of the three distance functions on the starting data -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

abbrev StatePair := Triple3 × Triple3
def stateOf (F : ℝ → Triple3) (t : ℝ) : StatePair := (F t,deriv F t)
def fieldOf (M : Masses) (a : StatePair) : StatePair := (a.2,M.accel a.1)
def region (d : ℝ) : Set StatePair := {a | Apart a.1 d}
def speedBound (M : Masses) (d : ℝ) : NNReal :=
  ⟨max 1 (rate M d),le_trans zero_le_one (le_max_left _ _)⟩

lemma field_lip (M : Masses) (hd : 0 < d) :
    LipschitzOnWith (speedBound M d) (fieldOf M) (region d) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro a ha b hb
  have ht : ‖a.1-b.1‖ ≤ ‖a-b‖ := by rw [Prod.norm_def (a-b)]; exact le_max_left _ _
  have hu : ‖a.2-b.2‖ ≤ ‖a-b‖ := by rw [Prod.norm_def (a-b)]; exact le_max_right _ _
  rw [Prod.norm_def (fieldOf M a - fieldOf M b)]
  refine max_le (hu.trans ?_) ((accel_lip M hd ha hb ht).trans ?_)
  · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

structure Clear (M : Masses) (F : ℝ → Triple3) (d z : ℝ) : Prop where
  pos : 0 < d
  curve : FlowPiece (fieldOf M) (· ∈ region d) z (stateOf F)

theorem clear_of_physical (H : MaximalFlight M Q V D F) (hd : 0 < d)
    (hr : Icc 0 z ⊆ D) (ha : ∀ t ∈ Icc 0 z, Apart (F t) d) :
    Clear M F d z := by
  refine ⟨hd,fun t ht => ⟨ha t ht,?_⟩⟩
  obtain ⟨_,hp,hv⟩ := (H.flight.laws _ (hr ht)).regular ((ha t ht).ordinary hd)
  exact hp.hasDerivAt.prodMk hv

theorem distance_control {G : ℝ → Triple3} (hf : Clear M F d z)
    (hg : Clear M G d z) (ht : t ∈ Icc 0 z) (p : Pair) :
    |distance F p t - distance G p t| ≤
      dist (stateOf F 0) (stateOf G 0) * (2 * exp (speedBound M d * z)) := by
  have hd := Escape.same_time (field_lip M hf.pos) ht.1
    (hf.curve.prefix ht.2) (hg.curve.prefix ht.2)
  have hu : ‖F t-G t‖ ≤ dist (stateOf F t) (stateOf G t) := by
    rw [Prod.dist_eq,dist_eq_norm]
    exact le_max_left _ _
  refine ((abs_norm_sub_norm_le _ _).trans (edge_error p (hu.trans hd))).trans ?_
  have h : exp (speedBound M d * t) ≤ exp (speedBound M d * z) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (speedBound M d).2)
  linarith only [mul_le_mul_of_nonneg_left h (dist_nonneg (x:=stateOf F 0) (y:=stateOf G 0))]

variable {P₀ : ℝ → ℝ → Triple3}

theorem uniform_in_time (hc : ContinuousOn (fun y => stateOf (P₀ y) 0) (Icc (-1:ℝ) 1))
    (ha : ∀ y ∈ Icc (-1:ℝ) 1, Clear M (P₀ y) d z)
    (hx : x ∈ Icc (-1:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Icc (-1:ℝ) 1, dist y x < δ → ∀ p, ∀ t ∈ Icc 0 z,
      |distance (P₀ y) p t - distance (P₀ x) p t| < ε := by
  have hm : 0 < 2 * exp (speedBound M d * z) := by positivity
  obtain ⟨δ,hδ,ht⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) _ (div_pos hε hm)
  refine ⟨δ,hδ,fun y hy h p t hu => ?_⟩
  exact (distance_control (ha y hy) (ha x hx) hu p).trans_lt ((lt_div_iff₀ hm).mp (ht hy h))

end Ribbon.Recover

end Newton

end ThreeBody.Space
