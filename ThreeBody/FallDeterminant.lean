module

public import ThreeBody.FallRates

/-! # Reducing the matrix equation without dividing by the triangle area -/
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

lemma scalar_rate {x p v q δ l : ℝ} (hd : 0 < d)
    (hδ : d^2 * δ * Cut.J M x = d*q*(-Cut.J M x*v + Cut.A M x*p) - Cut.kinetic M x p v)
    (hl : l * d^2 = Cut.load M x) :
    -3/2*v*(-q) + d * (-(-q^2 + 2*δ - l)) -
      2 * (d⁻¹ * (Cut.g M x - v^2/2)) =
        d⁻¹ * Cut.rhs M x p v (d*(-q)-2*v) := by
  have hj := Cut.J_pos M x
  rw [mul_comm (d^2),mul_assoc] at hδ
  rw [(eq_div_iff (mul_pos (sq_pos_of_pos hd) hj).ne').mpr hδ,
    (eq_div_iff (sq_pos_of_pos hd).ne').mpr hl]
  unfold Cut.rhs Cut.drift Cut.restoring Cut.kinetic Cut.B
  field_simp
  ring

namespace Directed
variable (D : Directed M h T F z R e)
include D

lemma det_form (ht : t ∈ Ico 0 T) :
    (R t).det * (‖(columns F z).x t‖^2+‖(columns F z).y t‖^2) =
      (R t).tr * (columns F z).radial t - (columns F z).energy2 t := by
  rcases ht.1.eq_or_lt with hi|hi
  · subst t
    simp [D.start,Form.det,Form.tr,Path.energy2,D.rest.1,D.rest.2]
  exact D.supported.determinant ⟨hi,ht.2⟩

lemma determinant (ht : t ∈ Ico 0 T) :
    scale (width e (z t).1)^2 * (R t).det * Cut.J M (ratio e (z t).1) =
      scale (width e (z t).1) * (R t).tr *
        (-Cut.J M (ratio e (z t).1) * contraction e (z t).1 (z t).2 +
        Cut.A M (ratio e (z t).1) * speed e (z t).1 (z t).2) -
      Cut.kinetic M (ratio e (z t).1) (speed e (z t).1 (z t).2)
        (contraction e (z t).1 (z t).2) := by
  have hh := Ico_subset_Icc_self ht
  have hr := D.span_pos hh
  rw [← D.kinetic hh,scale,mul_pow,sq_sqrt hr.le]
  linear_combination width e (z t).1 * M.total * D.det_form ht -
    width e (z t).1 * (R t).det * D.inertia hh +
    width e (z t).1 * (R t).tr * D.radial hh

theorem dk (ht : t ∈ Ico 0 T) :
    HasDerivAt (track e z R).k ((track e z R).rate t *
      Cut.rhs M ((track e z R).x t) ((track e z R).p t)
        ((track e z R).v t) ((track e z R).k t)) t := by
  have hh := Ico_subset_Icc_self ht
  have hr := D.span_pos hh
  have hd : 0 < scale (width e (z t).1) := mul_pos hr (sqrt_pos.mpr hr)
  have ha : HasDerivAt (fun t => (R t).tr)
      (-((R t).tr)^2 + 2*(R t).det - (loadAt F (z t).1).tr) t :=
    (D.supported.jet _ ht).trace
  have de := ((D.dscale hh).mul ha.neg).sub ((D.dv hh).const_mul 2)
  rw [Pi.neg_apply,scalar_rate hd (D.determinant ht) (D.trace_load hh)] at de
  exact de

end Directed

end Flat

end Edge

end ThreeBody.Release
