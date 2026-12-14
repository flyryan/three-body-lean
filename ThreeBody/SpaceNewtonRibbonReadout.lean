module

public import ThreeBody.SpaceNewtonRibbonSpan

/-! # Certified radial product and slope enclosures in the true motion -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}

noncomputable def ray (F : ℝ → Triple3) (i : Pair) (s h : ℝ) :=
  radialPair (approach F i s h) (measuredVelocity F i s h)
noncomputable def rise (M : Masses) (F : ℝ → Triple3) (i : Pair) (s h : ℝ) :=
  slopePair (approach F i s h) (measuredVelocity F i s h) (measuredAccel M F i s h)

structure Readout (M : Masses) (F : ℝ → Triple3) (i : Pair)
    (s h : ℝ) (R : ℕ) (f : Table) (x k d e a : ℝ) : Prop where
  forward : 0 < h
  scale : 0 < R
  parameter : |x| ≤ 1
  law : PairLaw (approach F i s h) (measuredVelocity F i s h) (measuredAccel M F i s h)
  floor : ∀ t ∈ Icc (0:ℝ) 1, k ≤ ‖approach F i s h t‖
  positive : ∀ t ∈ Icc (0:ℝ) 1, k ≤ atScale R f x t
  dist : ∀ t ∈ Icc (0:ℝ) 1, |‖approach F i s h t‖ - atScale R f x t| ≤ d
  radial : ∀ t ∈ Icc (0:ℝ) 1, |ray F i s h t -
    atScale R f x t * atScale R (diff f) x t| ≤ e
  slope : ∀ t ∈ Icc (0:ℝ) 1, |rise M F i s h t -
    (atScale R f x t * atScale R (diff (diff f)) x t + atScale R (diff f) x t^2)| ≤ a

def rangeFee (C : Setup) (g : Sheet) (r : Bill) := 2*r.dq + g.layout.error C.size/C.away

lemma Tube.readout (hg : g.Fence C r₁.dq) (hh : Tube C b₁ g r₁ M x F t) (i : Pair)
    (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    let R := C.size
    let s := b₁.time C.size x
    let h := timeValue C.size g.span x
    let f := optic g i
    ((pick i g.optics).guard R:ℝ) ≤ ‖approach F i s h t‖ ∧
    ((pick i g.optics).guard R:ℝ) ≤ atScale R f x t ∧
    |‖approach F i s h t‖ - atScale R f x t| ≤ rangeFee C g r₁ ∧
    |ray F i s h t - atScale R f x t * atScale R (diff f) x t| ≤ radialFee R g r₁ ∧
    |rise M F i s h t - (atScale R f x t * atScale R (diff (diff f)) x t +
      atScale R (diff f) x t^2)| ≤ slopeFee R g r₁ := by
  obtain ⟨hd,hm,_⟩ := hg.spec i hx ht
  have hb := (abs_norm_sub_norm_le _ _).trans (edge_error i hh.position.le)
  have hu := (hg.secure i).2.1
  have he := (Rat.cast_le.mpr hu : (_:ℝ) ≤ _).trans (atScale_low _ C.size hx ht)
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div] at he
  dsimp only
  have hε := (abs_nonneg _).trans hd
  refine ⟨?_,?_,?_,?_⟩
  · unfold approach
    linarith only [hm,(abs_le.mp hb).1]
  · unfold optic
    linarith only [he,hε,hg.radius]
  · simp only [rangeFee,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div]
    exact (abs_sub_le _ _ _).trans (add_le_add hb hd)
  obtain ⟨hq,hv,ha⟩ := hh.gaps i
  obtain ⟨uq,uv,ua⟩ := bounds_fit C.size g i hx ht
  obtain ⟨hj,hk⟩ := Sheet.area_jet hg.size hg.bits hg.test i hx ht
  constructor
  · simp only [radialFee,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
    exact (abs_sub_le _ _ _).trans (add_le_add (estimated_inner hq hv uq uv) hj)
  · simp only [slopeFee,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,
      two_mul]
    have ha₀ := estimated_inner hq ha uq ua
    have hv₀ := estimated_inner hv hv uv uv
    refine (abs_sub_le _ _ _).trans (add_le_add ?_ hk)
    unfold rise slopePair
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ha₀ hv₀)

variable (hg : Paid C b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (H : Dynamics M F)
  (hx : |x| ≤ 1) (hb : At C.size b₁ x F)
include hg hl hn H hx hb

lemma Paid.pair (i : Pair) :
    let R := C.size
    let s := b₁.time R x
    let h := timeValue R g.span x
    PairLaw (approach F i s h) (measuredVelocity F i s h) (measuredAccel M F i s h) := by
  let h := timeValue C.size g.span x
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    H.laws _ ((hg.apart hl hn H hx hb ht).ordinary hg.fence.away)
  constructor
  · intro t ht
    exact edge_deriv i ((hp t ht).1.scomp t (aff_deriv _ _ _))
  · intro t ht
    have ha := ((hp t ht).2.scomp t (aff_deriv _ h _)).const_smul h
    rw [smul_smul,← sq] at ha
    exact edge_deriv i ha

theorem Paid.readout (i : Pair) :
    Readout M F i (b₁.time C.size x) (timeValue C.size g.span x)
      C.size (optic g i) x ((pick i g.optics).guard C.size)
      (rangeFee C g r₁) (radialFee C.size g r₁) (slopeFee C.size g r₁) := by
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    Tube.readout hg.fence (hg.tube hl hn H hx hb ht) i hx (in_unit ht)
  exact ⟨hg.fence.span_pos hx,hg.fence.size,hx,hg.pair hl hn H hx hb i,
    fun t ht => (hh t ht).1,fun t ht => (hh t ht).2.1,fun t ht => (hh t ht).2.2.1,
    fun t ht => (hh t ht).2.2.2.1,fun t ht => (hh t ht).2.2.2.2⟩

end Ribbon

end Newton

end ThreeBody.Space
