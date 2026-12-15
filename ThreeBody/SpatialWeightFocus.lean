module

public import ThreeBody.SpatialWeightDensity

/-! # Long first waits localize the launch near the accumulation velocity -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
/-- All sufficiently small targets in this event force launch in any
given neighborhood of x. -/
def Focus (x : ℝ) (A : ℝ → Set ℝ) : Prop :=
  ∀ U ∈ 𝓝 x, ∀ᶠ R : ℝ in 𝓝[>] 0, A R ⊆ U

/-- No hits in an arbitrary fixed prefix of the pass sequence. -/
def Waits (φ : ℝ → ℝ) (A : ℝ → Set ℝ) : Prop :=
  ∀ N : ℕ, ∀ᶠ R : ℝ in 𝓝[>] 0, A R ⊆ late φ N R

variable {A : ℝ → Set ℝ}

/-- The order of the collision settings and a coarse pass bound suffice
for all time schedules. -/
lemma Waits.focus (hw : Waits φ A) (H : Curve φ) : Focus H.tuned A := by
  intro U hu
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨N,hN⟩ := (H.accumulates.eventually
    (gt_mem_nhds (show H.tuned < H.tuned+δ/2 by linarith))).exists
  have ht := (tendsto_nhdsWithin_iff.mp (radius (show (0:ℝ)<3 by norm_num))).1
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < δ/2 by positivity)),hw N,
    hsmall.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with R hh hA hR hr
  intro k hk
  obtain ⟨hl,hn⟩ := hA hk
  obtain ⟨i,hi⟩ := some_hit H hR.le hl
  have he : N ≤ i :=
    le_of_not_gt fun hx => hn (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hx,hi⟩⟩)
  obtain ⟨F⟩ := H.pull hi.1
  have hd := (H.pass F i).1.trans_lt ((iff_hit F).mp hi)
  have hr' : 0 < R := hr
  have hb : |k-H.contact i| ≤ 3*√R := by
    by_contra! hno
    have hh' := pow_le_pow_left₀ (show 0 ≤ 3*√R by positivity) hno.le 2
    rw [mul_pow, sq_sqrt hr'.le,sq_abs] at hh'
    linarith
  have hu' := H.ordered.antitone he
  have hw' := H.above i
  apply hs
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  rw [abs_le] at hb
  constructor <;> linarith

lemma wait_counts {N : ℝ → ℕ} (hn : Tendsto N (𝓝[>] 0) atTop) :
    Waits φ (fun R => late φ (N R) R) := by
  intro n
  filter_upwards [hn.eventually (eventually_ge_atTop n)] with R h
  rintro k ⟨hk,hw⟩
  refine ⟨hk,fun hi => hw ?_⟩
  simp only [within,mem_iUnion] at hi ⊢
  obtain ⟨i,hi,hs⟩ := hi
  exact ⟨i,hi.trans_le h,hs⟩

lemma wait_clock (H : Curve φ) {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) atTop) :
    Waits φ (fun R => close φ R \ before φ (f R) R) := by
  intro n
  filter_upwards [hf.eventually (eventually_gt_atTop (6*((n:ℝ)+1)))] with R h
  rintro k ⟨hk,hw⟩
  refine ⟨hk,fun hi => hw ?_⟩
  obtain ⟨F⟩ := H.pull hk.1
  obtain ⟨i,hi,hs⟩ := (iff_within F).mp hi
  have ht := (F.date_pos i).le
  refine ⟨hk.1,F.D,F.f,F.trial.run,F.date i,ht,?_,(F.duration ht).1,hs⟩
  have hm : (i:ℝ) ≤ n := by exact_mod_cast hi.le
  linarith only [h,hm,(F.date_range i).2]

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
