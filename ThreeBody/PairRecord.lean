module

public import ThreeBody.PairPower
public import ThreeBody.LineSchedule

/-! # Recovering the normalized close-pair equations from any limiting record -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

variable [ProperSpace E] {A : Axes E}

open EndGap Hill Slice

theorem unit_sample (hh : 0 < h) (x : graph A M h) (hf : Hill.positive (finish x))
    (hs : between .two (source x)) (ha : (source x).1 = 1) :
    ∃ D : Sample M, D.h = h ∧ D.T = duration x ∧
      D.ε = spacing .two (source x) ∧ D.ratio = spacing .two (finish x) ∧
      D.endGap = (finish x).1 ∧ D.endSpan = (finish x).2.2 := by
  obtain ⟨F,hF⟩ := M.exists_euler
  obtain ⟨he,⟨B⟩⟩ := realized_limit (T := duration x) (s := source x) (u := finish x) hh x.property
  obtain ⟨z,R,K,h₁,h₂⟩ := B.marked A hF hf
  have hi := (congrArg distances h₁).trans he
  obtain ⟨e,D⟩ := Flat.direct K (hi.symm ▸ hs)
  let P := Flat.track e z R
  have hw : (source x).2.2 = P.r 0 := by rw [← hi,D.lengths D.before]
  have hy : (finish x).2.2 = P.r (duration x) := by rw [← h₂,D.lengths D.last]
  have H : EndFall M h (duration x) P := by
    refine ⟨D.focus,fun _ ht => D.span_pos ht,fun _ _ => rfl,?_,fun _ ht => D.dv ht,?_⟩
    · intro t ht
      have hr := sqrt_pos.mpr (D.span_pos ht)
      change HasDerivAt (fun t => Flat.width e (z t).1)
        (-Flat.contraction e (z t).1 (z t).2 / √(Flat.width e (z t).1)) t
      rw [Flat.contraction,neg_neg,mul_div_cancel_left₀ _ hr.ne']
      exact D.dr ht
    rw [← hi,D.lengths D.before] at ha
    exact ha
  obtain ⟨Y,Z,hz⟩ := linear_zero D.focus
  obtain ⟨ht,hd⟩ := extent hh x
  have hl := (distance_bounds hd).2.2
  rw [hw,hy] at hl
  refine ⟨⟨h,duration x,P,Y,Z,H,hz,(le_abs_self _).trans ht,(le_abs_self _).trans hl⟩,
    rfl,rfl,?_,?_,?_,hy.symm⟩
  · rw [← hi];exact (D.read D.before).symm
  · rw [← h₂];exact (D.read D.last).symm
  rw [← h₂,D.lengths D.last]
  rfl

/-- The length unit is the starting gap between bodies one and two. -/
structure Matches (h : ℝ) (s : Triple) (T : ℝ) (u : Triple) (D : Sample M) : Prop where
  pos : 0 < s.1
  energy : D.h = s.1 * h
  time : D.T = T / factor s.1
  initial : D.ε = spacing .two s
  final : D.ratio = spacing .two u
  gap : u.1 = s.1 * D.endGap
  span : u.2.2 = s.1 * D.endSpan

theorem sample_of_record (hh : 0 < h) (x : graph A M h) (hf : Hill.positive (finish x))
    (hs : between .two (source x)) :
    ∃ D : Sample M, Matches h (source x) (duration x) (finish x) D := by
  have ha : 0 < (source x).1 :=
    (gapBound_pos M hh).trans_le (full_start (s := source x) hh x.property).1
  have hp := inv_pos.mpr ha
  let y : graph A M ((source x).1 * h) := ⟨_,resize_graph A ha x⟩
  obtain ⟨D,he,ht,h₁,h₂,hg,hr⟩ := unit_sample (mul_pos ha hh) y (scaled_positive hf hp)
    (between_scale hs _) (inv_mul_cancel₀ ha.ne')
  refine ⟨D,ha,he,ht,h₁.trans (spacing_scale _ _ hp),h₂.trans (spacing_scale _ _ hp),?_,?_⟩
  · rw [hg];exact (mul_inv_cancel_left₀ ha.ne' _).symm
  rw [hr];exact (mul_inv_cancel_left₀ ha.ne' _).symm

end Edge

end ThreeBody.Release
