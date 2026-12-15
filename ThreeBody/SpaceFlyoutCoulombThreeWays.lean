module

public import ThreeBody.SpaceFlyoutCoulombDisperse

/-! # The trichotomy for an arbitrary body separating at least linearly -/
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
open RadialPhase (instant outside)
open Flyout (innerMass outerMass inner_pos outer_pos left right left_pos right_pos)
open Detection (positive_gravity dilation radial effect)
open Ejection (Ejected)
variable {h u : ℝ}

def RelativeVelocity (f : ℝ → Triple3) (U : E) :=
  Tendsto (fun t => pair (deriv f t)) atTop (𝓝 U) ∧
    Tendsto (fun t => t⁻¹ • pair (f t)) atTop (𝓝 U)

def Marginal (M : Masses) (f : ℝ → Triple3) :=
  RelativeVelocity f 0 ∧
    Tendsto (fun t => lengthAt f t^3/t^2) atTop (𝓝 (9/2*gm M))

def Separate (f : ℝ → Triple3) :=
  ∃ U : E, 0 < ‖U‖ ∧ RelativeVelocity f U

lemma Channel.marginal (j : Channel M e D f) (hh : j.limit = 0) :
    Marginal M f := by
  obtain ⟨U,hn,hv,hu⟩ := j.vectors hh.ge
  have hz : U = 0 := norm_eq_zero.mp (by simpa [hh] using hn)
  subst U
  exact ⟨⟨hv,hu⟩,j.parabolic hh⟩

lemma Channel.separate (j : Channel M e D f) (hh : 0 < j.limit) :
    Separate f := by
  obtain ⟨U,hn,hv,hu⟩ := j.vectors hh.le
  exact ⟨U,hn.symm ▸ (Real.sqrt_pos.mpr (mul_pos two_pos hh)),hv,hu⟩

theorem channel_trichotomy (H : Flight M e D f) (h : Ejected D f) :
    ∃ W : E, Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
      Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 W) ∧
      ((2*e < outerMass M*‖W‖^2 ∧ Outcome D f) ∨
       (2*e = outerMass M*‖W‖^2 ∧ 0 < e ∧ Marginal M f) ∨
       (outerMass M*‖W‖^2 < 2*e ∧ Separate f)) := by
  obtain ⟨j⟩ := channel H h
  refine ⟨j.W,j.velocity,j.outer,?_⟩
  have he : j.limit * innerMass M = e - outerMass M * (‖j.W‖^2/2) :=
    div_mul_cancel₀ _ (inner_pos M).ne'
  rcases lt_trichotomy j.limit 0 with hl|hl|hl
  · exact Or.inl ⟨by linarith only [he,mul_neg_of_neg_of_pos hl (inner_pos M)],j.stays hl⟩
  · have hh : 0 < e := lt_of_not_ge fun hz => hl.not_lt (j.deficit hz)
    exact Or.inr (Or.inl ⟨by rw [hl] at he; linarith only [he],hh,j.marginal hl⟩)
  exact Or.inr (Or.inr ⟨by linarith only [he,mul_pos hl (inner_pos M)],j.separate hl⟩)

theorem three_ways (H : Flight M e D f) (h : Ejected D f)
    (hW : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) :
    (Outcome D f ↔ 2*e < outerMass M*‖W‖^2) ∧
    (Marginal M f ↔ 2*e = outerMass M*‖W‖^2) ∧
    (Separate f ↔ outerMass M*‖W‖^2 < 2*e) := by
  obtain ⟨j⟩ := channel H h
  have h₀ := tendsto_nhds_unique hW j.velocity
  subst W
  have hn : ¬(Marginal M f ∧ Separate f) := by
    rintro ⟨⟨⟨hv,_⟩,_⟩,U,hu,hi,_⟩
    have ha := tendsto_nhds_unique hi hv
    rw [ha,norm_zero] at hu
    exact lt_irrefl _ hu
  have hq (hg : Outcome D f) : ¬ Marginal M f ∧ ¬ Separate f := by
    have hi := (j.bounded_iff.mp hg).le
    obtain ⟨_,T,B,_,hb⟩ := hg
    constructor
    · rintro ⟨_,hl⟩
      have hp := mul_pos (by norm_num : (0:ℝ)<9/2) (gm_pos M)
      have he := le_of_tendsto_of_tendsto hl ((tendsto_pow_atTop
        (by decide : 2 ≠ 0)).const_div_atTop (B^3)) (by
          filter_upwards [eventually_ge_atTop T] with t ht
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 3)
            (sq_nonneg _))
      exact hp.not_ge he
    rintro ⟨U,hu,_,hi'⟩
    have hh : ‖U‖ = 0 := tendsto_nhds_unique (hi'.norm.congr' (by
      filter_upwards [j.late] with t ht
      rw [norm_smul_of_nonneg (inv_pos.mpr (j.pos ht)).le,inv_mul_eq_div]
      rfl)) (j.sublinear hi)
    exact hu.ne hh.symm
  obtain ⟨W,hw,_,hs⟩ := channel_trichotomy H h
  have hw' := tendsto_nhds_unique hw j.velocity
  subst W
  rcases hs with ⟨hc,ho⟩ | ⟨hc,_,ho⟩ | ⟨hc,ho⟩
  · exact ⟨iff_of_true ho hc,iff_of_false (hq ho).1 hc.ne,iff_of_false (hq ho).2 hc.not_gt⟩
  · exact ⟨iff_of_false (fun ht => (hq ht).1 ho) hc.not_lt,iff_of_true ho hc,
      iff_of_false (fun ht => hn ⟨ho,ht⟩) hc.not_gt⟩
  exact ⟨iff_of_false (fun ht => (hq ht).2 ho) hc.not_gt,
    iff_of_false (fun ht => hn ⟨ht,ho⟩) hc.ne',iff_of_true ho hc⟩

end Tidal.LongRange

end ThreeBody.Space
