module

public import ThreeBody.SpatialNoiseContact

/-! # A sharp upper bound for exact collisions under bounded rounding -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Noise
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Precise Reduce.Five Moments
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
open Slow.Tube
variable {p q k l r s a b t d ε R : ℝ} {n m i : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
variable {u v : ℝ → ℝ}
lemma measurable_collision (h : Perturb p d u v) (hd : d ≤ room)
    (hu : Measurable u) (hv : Measurable v) : MeasurableSet (collision u v) := by
  let z : ℝ → ℝ × ℝ := fun k => (u k,v k)
  let L (n : ℕ) := plane ∩ gapAt n ⁻¹' {0}
  have hL (n : ℕ) : IsClosed (L n) :=
    (gap_continuous n).preimage_isClosed_of_isClosed (isClosed_Ici.prod isClosed_Icc)
      isClosed_singleton
  have hz : Measurable z := hu.prodMk hv
  have he : collision u v = ⋃ n, rightInterval ∩ z ⁻¹' L n := by
    ext k
    rw [mem_iUnion]
    by_cases hk : k ∈ rightInterval
    · have hl := valid hd h hk
      have hm : z k ∈ plane := ⟨(h _ hk).1,abs_le.mp hl⟩
      rw [contact_reading hk (h _ hk).1 hl]
      simp only [hk,mem_inter_iff,L,mem_preimage,hm,true_and,mem_singleton_iff]
      rfl
    simp [hk,collision]
  rw [he]
  exact MeasurableSet.iUnion fun n => measurableSet_Icc.inter ((hL n).measurableSet.preimage hz)

variable (H : Signal p)
include H

theorem necessary (h : Perturb p d u v) (hd : d ≤ room) :
    collision u v ⊆ around H.one d := by
  intro k hk
  have he := hk.1
  obtain ⟨i,hi⟩ := (contact_iff he (h k he).1 (valid hd h he)).mp hk
  have hh := nearby H.one h he i
  rw [abs_sub_comm,sub_eq_zero.mpr hi,sub_zero] at hh
  exact (member _).mpr ⟨i,exclusion H he (hh.trans hd),hh⟩

theorem bound (h : Perturb p d u v) (h₀ : 0 ≤ d) (hd : d ≤ room) :
    fraction (collision u v) ≤ 44*10^12*d := by
  rw [←area H h₀ hd]
  exact fraction_le (necessary H h hd) (finite_windows (Curve.constant H.one) d 19629 22)

end Tidal.Shooting.Noise

end ThreeBody.Space
