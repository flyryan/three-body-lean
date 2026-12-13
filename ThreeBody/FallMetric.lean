module

public import ThreeBody.FallForce

/-! # Inertia, kinetic energy and contraction on a line -/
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

namespace Flat
open Submodule
variable {z w : ℝ → State E} {R B : ℝ → Form} {e f : E}

lemma inner_gaps (M : Masses) (he : ‖e‖ = 1) (ha : Along e Q) (hb : Along e V) :
    M.total * M.relative Q V =
      M.m₁*M.m₂ * (nearGap e Q * nearGap e V) +
      M.m₂*M.m₃ * (farGap e Q * farGap e V) +
      M.m₁*M.m₃ * (width e Q * width e V) := by
  have ht := M.total_pos
  change M.total * (M.m₁*M.m₂/M.total * ⟪leftGap Q,leftGap V⟫ +
    M.m₂*M.m₃/M.total * ⟪rightGap Q,rightGap V⟫ +
    M.m₁*M.m₃/M.total * ⟪Q.2.2-Q.1,V.2.2-V.1⟫) = _
  simp only [ha.1,ha.2,hb.1,hb.2,ha.outer,hb.outer,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he]
  field_simp

namespace Directed
variable (D : Directed M h T F z R e)
include D

lemma inertia (ht : t ∈ Icc 0 T) :
    M.total * (‖(columns F z).x t‖^2 + ‖(columns F z).y t‖^2) =
      (width e (z t).1)^2 * Cut.J M (ratio e (z t).1) := by
  have ha := (D.axis ht).1
  change M.total * (‖(F.project (z t).1).1‖^2+‖(F.project (z t).1).2‖^2) = _
  rw [← M.spread_eq D.frame,Masses.spread,inner_gaps M D.unit ha ha,
    (D.side_eq ht).1,(D.side_eq ht).2,Cut.J]
  ring

lemma radial (ht : t ∈ Icc 0 T) :
    M.total * (columns F z).radial t = √(width e (z t).1) *
      (-Cut.J M (ratio e (z t).1) * contraction e (z t).1 (z t).2 +
        Cut.A M (ratio e (z t).1) * speed e (z t).1 (z t).2) := by
  have hr := D.span_pos ht
  obtain ⟨ha,hb⟩ := D.axis ht
  rw [show (columns F z).radial t = M.relative (z t).1 (z t).2 from
    (M.relative_eq D.frame _ _).symm,inner_gaps M D.unit ha hb,
    (D.side_eq ht).1,(D.side_eq ht).2]
  have hv : farGap e (z t).2 = width e (z t).2 - nearGap e (z t).2 := by
    rw [width_eq,add_sub_cancel_left]
  rw [hv,Cut.J,Cut.A,contraction,speed]
  ring_nf
  simp only [sq_sqrt hr.le]
  ring

lemma kinetic (ht : t ∈ Icc 0 T) :
    M.total * (columns F z).energy2 t * width e (z t).1 =
      Cut.kinetic M (ratio e (z t).1) (speed e (z t).1 (z t).2)
        (contraction e (z t).1 (z t).2) := by
  have hr := D.span_pos ht
  have hb := (D.axis ht).2
  rw [show (columns F z).energy2 t = M.spread (z t).2 from
    (M.spread_eq D.frame _).symm,Masses.spread,inner_gaps M D.unit hb hb]
  have hv : farGap e (z t).2 = width e (z t).2 - nearGap e (z t).2 := by
    rw [width_eq,add_sub_cancel_left]
  rw [hv,Cut.kinetic,Cut.J,Cut.A,Cut.C,contraction,speed]
  ring_nf
  simp only [sq_sqrt hr.le]

theorem conserved (ht : t ∈ Icc 0 T) :
    Cut.kinetic M (ratio e (z t).1) (speed e (z t).1 (z t).2) (contraction e (z t).1 (z t).2)
      = 2*M.total*(Cut.V M (ratio e (z t).1)-h*width e (z t).1) := by
  have hr := D.span_pos ht
  have he := (D.supported.energy ht).trans D.energy
  rw [Path.h,show F.frame.V ((columns F z).x t) ((columns F z).y t) =
    M.binding (z t).1 from (M.binding_eq D.frame _).symm,D.binding ht] at he
  rw [← D.kinetic ht]
  field_simp at he
  linear_combination M.total * he

lemma contracting (ht : t ∈ Icc 0 T) :
    0 ≤ Cut.J M (ratio e (z t).1)*contraction e (z t).1 (z t).2 -
      Cut.A M (ratio e (z t).1)*speed e (z t).1 (z t).2 := by
  have hv := mul_nonpos_of_nonneg_of_nonpos M.total_pos.le (D.toMarked.inward ht)
  rw [D.radial ht] at hv
  have hh := nonpos_of_mul_nonpos_right hv (sqrt_pos.mpr (D.span_pos ht))
  linarith only [hh]

end Directed

end Flat

end Edge

end ThreeBody.Release
