module

public import ThreeBody.WaveFiveFinite

/-! # Measurability of visits under two jointly perturbed velocities -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Reduce.Five
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
variable {p q k l r t : ℝ} {n : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
open Slow.Tube Depth
variable {u v : ℝ → ℝ}

def plane : Set (ℝ × ℝ) := Ici 1 ×ˢ Icc (-(1/100)) (1/100)

lemma joint_reading (n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : |k| ≤ 1/100)
    (hl : |l| ≤ 1/100) (he : |k-l| ≤ r) (hs : |p-q| ≤ 3*r) :
    |(Pass.atIndex n).depth p k - (Pass.atIndex n).depth q l| ≤ 2*r := by
  obtain ⟨F⟩ := sweep hp hk
  obtain ⟨G⟩ := sweep hq hl
  let i := Pass.atIndex n
  have hh := i.compare F G he hs
  have hm := (F.compare G n he hs).1
  have hd := (i.value F).discrepancy (i.value G)
  have hj : i.spin p k = F.reading n := F.measure_eq n
  have hj' : i.spin q l = G.reading n := G.measure_eq n
  rw [hj,hj'] at hd
  linarith only [hd,hh,hm,he,abs_nonneg (k-l),
    abs_sub_abs_le_abs_sub (F.reading n-G.reading n) (k-l),
    abs_sub_abs_le_abs_sub (i.depth p k-i.depth q l) (F.reading n-G.reading n)]

def gapAt (n : ℕ) (x : ℝ × ℝ) := (Pass.atIndex n).depth x.1 x.2 ^ 2 / 4

theorem gap_continuous (n : ℕ) : ContinuousOn (gapAt n) plane := by
  have h : ContinuousOn (fun x : ℝ × ℝ => (Pass.atIndex n).depth x.1 x.2) plane := by
    rw [Metric.continuousOn_iff]
    intro x hx ε he
    refine ⟨ε/3,by positivity,?_⟩
    intro y hy hd
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at hd
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (joint_reading n hy.1 hx.1 (abs_le.mpr hy.2) (abs_le.mpr hx.2)
      hd.2.le (by linarith only [hd.1,he])) (by linarith)
  exact (h.pow 2).div_const _

theorem success_measurable (he : Allowed p u v) (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet (success u v) := by
  let z : ℝ → ℝ × ℝ := fun k => (u k,v k)
  let L (n : ℕ) := plane ∩ gapAt n ⁻¹' Ici (1/10^34)
  have hL (n : ℕ) : IsClosed (L n) :=
    (gap_continuous n).preimage_isClosed_of_isClosed (isClosed_Ici.prod isClosed_Icc) isClosed_Ici
  have hz : Measurable z := hu.prodMk hv
  have h : success u v = ⋃ n, rightInterval \ (z ⁻¹' L n) := by
    ext k
    rw [success,mem_ofPred_eq,mem_iUnion]
    by_cases hk : k ∈ rightInterval
    · obtain ⟨hp,_,_,hd⟩ := he k hk
      have hl : |v k| ≤ 1/100 := by
        rw [rightInterval,mem_Icc] at hk
        rw [abs_le] at hd ⊢
        constructor <;> linarith
      have hm : z k ∈ plane := ⟨hp,abs_le.mp hl⟩
      rw [open_pass (Curve.constant hp) (by norm_num)]
      simp only [hk,hl,true_and,Set.mem_sdiff,mem_preimage,L,mem_inter_iff,hm,mem_Ici,not_le]
      rfl
    simp [hk]
  rw [h]
  exact MeasurableSet.iUnion fun n => measurableSet_Icc.diff ((hL n).measurableSet.preimage hz)

end Tidal.Shooting.Reduce.Five

end ThreeBody.Space
