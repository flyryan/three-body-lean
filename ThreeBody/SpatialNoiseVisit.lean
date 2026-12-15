module

public import ThreeBody.SpatialNoiseSandwich

/-! # A measurable event for any small target and measurable perturbation -/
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
lemma event_measurable (h : Perturb p d u v) (hd : d ≤ room)
    (hu : Measurable u) (hv : Measurable v) (hR : R ≤ 1) :
    MeasurableSet (event u v R) := by
  let z : ℝ → ℝ × ℝ := fun k => (u k,v k)
  let L (n : ℕ) := plane ∩ gapAt n ⁻¹' Ici R
  have hL (n : ℕ) : IsClosed (L n) :=
    (gap_continuous n).preimage_isClosed_of_isClosed (isClosed_Ici.prod isClosed_Icc) isClosed_Ici
  have hz : Measurable z := hu.prodMk hv
  have he : event u v R = ⋃ n, rightInterval \ (z ⁻¹' L n) := by
    ext k
    rw [event,mem_ofPred_eq,mem_iUnion]
    by_cases hk : k ∈ rightInterval
    · have hl := valid hd h hk
      have hm : z k ∈ plane := ⟨(h _ hk).1,abs_le.mp hl⟩
      rw [open_pass (Curve.constant (h _ hk).1) hR]
      simp only [hk,hl,true_and,Set.mem_sdiff,mem_preimage,L,mem_inter_iff,hm,mem_Ici,not_le]
      rfl
    simp [hk]
  rw [he]
  exact MeasurableSet.iUnion fun n => measurableSet_Icc.diff ((hL n).measurableSet.preimage hz)

/-- All target distances in (0,10⁻³⁰] get explicit bounds. -/
theorem scale (H : Signal p) (hr : 0 < R) (hm : R ≤ 1/10^30) :
    872/1000*10^14*√R ≤ fraction (event (fun _ => p) id R) ∧
    fraction (event (fun _ => p) id R) ≤ 888/1000*10^14*√R := by
  have ht := Real.sq_sqrt hr.le
  have hs := Real.sqrt_pos.mpr hr
  have hh : √R ≤ 1/10^15 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith only [hm]⟩
  have hw := finite_bound H (unperturbed H.one) le_rfl (hm.trans (by norm_num))
    (r:=198418/10^5*√R) (s:=20162/10^4*√R)
    (by positivity) (by linarith only [hs]) (by unfold room; linarith only [hh])
    (by rw [mul_pow,ht]; linarith only [hr]) (by rw [mul_pow,ht]; linarith only [hr])
  constructor <;> linarith only [hw.1,hw.2,hs]

end Tidal.Shooting.Noise

end ThreeBody.Space
