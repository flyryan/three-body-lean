module

public import ThreeBody.BrakeComparison

/-! # An earlier start creates a strict excess in the comparison -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

def waitValue (P : Path E) (x y : E) (t : ℝ) := P.radial t - (P.tensor t).Q x y

def later (P : Path E) (s : ℝ) : Path E :=
  ⟨fun t => P.x (s+t),fun t => P.y (s+t),fun t => P.v (s+t),fun t => P.w (s+t)⟩

lemma advance {f : ℝ → E} {v : E} (h : HasDerivAt f v (r+t)) :
    HasDerivAt (fun z => f (r+z)) v t := by
  simpa only [Function.comp_def,one_smul] using! h.scomp t ((hasDerivAt_id' t).const_add r)

namespace Arc
variable (H : Arc D T P)
include H

theorem cut (hr : 0 ≤ r) (hs : 0 < S) (he : r+S = T) : Arc D S (later P r) := by
  have hc : ContinuousOn (fun t => r+t) (Icc 0 S) := by fun_prop
  have hi : MapsTo (fun t => r+t) (Icc 0 S) (Icc 0 T) := fun _ hu =>
    ⟨add_nonneg hr hu.1,(add_le_add_right hu.2 r).trans_eq he⟩
  have hj (t : ℝ) (ht : t ∈ Ico 0 S) : r+t ∈ Ico 0 T :=
    ⟨add_nonneg hr ht.1,(add_lt_add_right ht.2 r).trans_eq he⟩
  refine ⟨hs,H.xc.comp hc hi,H.yc.comp hc hi,?_,fun u hu => H.rank _ (hj u hu),
    fun u hu => H.still _ (hj u hu),fun x y => H.nonpos (hj 0 (left_mem_Ico.mpr hs)) x y⟩
  intro u hu
  have hh := H.flow _ (hj u hu)
  exact ⟨hh.safe,advance hh.dx,advance hh.dy,advance hh.dv,advance hh.dw⟩

lemma wait_deriv (ht : t ∈ Ioo 0 T) (x y : E) :
    HasDerivAt (waitValue P x y)
      (D.V (P.x t) (P.y t) + 2*P.h D 0 +
       (‖(P.tensor t).X x y‖^2 + ‖(P.tensor t).Y x y‖^2) +
       (D.force (P.x t) (P.y t)).Q x y) t := by
  convert! (H.radial_deriv (Ioo_subset_Ico_self ht)).sub ((H.fan.jet ht).fixed x y) using 1
  rw [Euler.matrix_zero]
  ring

theorem wait_positive [Nonempty ι] (hp : Rest P) {x y : E} (hx : D.Regular x y)
    (he : P.h D 0 ≤ -D.V x y) (ht : t ∈ Ioo 0 T) : 0 < waitValue P x y t := by
  have hm : StrictMonoOn (waitValue P x y) (Ico 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (show ContinuousOn (waitValue P x y) (Ico 0 T) from fun u hu =>
        ((H.radial_deriv hu).continuousAt.sub
          (tensor_continuous (H.flow u hu) (H.rank u hu)
            (continuousAt_const (y := x)) (continuousAt_const (y := y)))).continuousWithinAt)
    rw [interior_Ico]
    intro u hu
    rw [(H.wait_deriv hu x y).deriv]
    have hh := D.defect_nonneg (H.regular (Ioo_subset_Ico_self hu)) hx
    unfold Euler.defect at hh
    linarith only [H.moving hu,H.speed (Ioo_subset_Ico_self hu),he,hh,
      sq_nonneg ‖(P.tensor u).X x y‖,sq_nonneg ‖(P.tensor u).Y x y‖]
  have hh := hm H.start (Ioo_subset_Ico_self ht) ht.1
  unfold waitValue at *
  rw [hp.radial,hp.zero,sub_zero] at hh
  exact hh

end Arc

end ThreeBody.Brake
