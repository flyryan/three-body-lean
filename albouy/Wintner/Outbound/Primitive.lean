module

public import Outbound.Box

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u b c : E} {F : E → E} {h k : ℝ → E} {a d s t : ℝ}

def integ (h : ℝ → E) (s : ℝ) := ∫ t in (0:ℝ)..s,h t

lemma short (l : s∈Icc 0 a) : uIcc 0 s ⊆ Icc 0 a := by
  rw [uIcc_of_le l.1]
  exact Icc_subset_Icc_right l.2

lemma cont_integ (z : 0≤a) (c : ContinuousOn h (Icc 0 a)) :
    ContinuousOn (integ h) (Icc 0 a) := by
  unfold integ
  simpa only [uIcc_of_le z] using (intervalIntegral.continuousOn_primitive_interval (μ:=volume) (f:=h)
    (a:=0) (b:=a) (by rw [uIcc_of_le z]; exact c.integrableOn_Icc)
    )

omit [NormedSpace ℝ E] in
lemma integ_int (c : ContinuousOn h (Icc 0 a)) (l : s∈Icc 0 a) :
    IntervalIntegrable h volume 0 s :=
  (c.mono (short l)).intervalIntegrable

lemma integ_zero (h : ℝ → E) : integ h 0=0 := intervalIntegral.integral_same

lemma diff_integ [CompleteSpace E] (c : ContinuousOn h (Icc 0 a)) (l : s∈Ioo 0 a) :
    HasDerivAt (integ h) (h s) s := by
  refine intervalIntegral.integral_hasDerivAt_right (integ_int c (Ioo_subset_Icc_self l))
    ?_ (c.continuousAt (Icc_mem_nhds l.1 l.2))
  exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (c.mono Ioo_subset_Icc_self) s l

lemma integ_bound (z : 0≤s) (w : ∀ t∈Icc 0 s, ‖h t‖≤d) : ‖integ h s‖≤d*s := by
  simpa only [integ,sub_zero,abs_of_nonneg z] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (f:=h) (a:=0) (b:=s) (C:=d)
      (by rw [uIoc_of_le z]; exact fun t p=>w t (Ioc_subset_Icc_self p)))

lemma gap_integ (l : s∈Icc 0 a)
    (c : ContinuousOn h (Icc 0 a)) (e : ContinuousOn k (Icc 0 a))
    (w : ∀ t∈Icc 0 s, dist (h t) (k t)≤d) : dist (integ h s) (integ k s)≤d*s := by
  rw [dist_eq_norm,integ,integ,←intervalIntegral.integral_sub (integ_int c l) (integ_int e l)]
  exact integ_bound (h:=fun t=>h t-k t) l.1 fun t p => by simpa only [dist_eq_norm] using w t p

end Outbound
