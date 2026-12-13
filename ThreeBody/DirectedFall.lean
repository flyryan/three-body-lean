module

public import ThreeBody.FallAxis
public import ThreeBody.RayTrack

/-! # Signed gaps, spacing ratio and scaled velocities on the entire closed interval -/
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

structure Directed (M : Masses) (h T : ℝ) (F : Gaps) (z : ℝ → State E)
    (R : ℝ → Form) (e : E) : Prop extends Marked M h T F z R where
  unit : ‖e‖ = 1
  initial : Along e (z 0).1
  first : 0 < nearGap e (z 0).1
  second : 0 < farGap e (z 0).1

theorem direct (H : Marked M h T F z R) (hm : between .two (distances (z 0).1)) :
    ∃ e, Directed M h T F z R e := by
  obtain ⟨e,he,ha,h₁,h₂⟩ := unit_axis (H.positive H.before) hm
  exact ⟨e,H,he,ha,h₁,h₂⟩

def ratio (e : E) (Q : Bodies E) := nearGap e Q / width e Q

def scale (r : ℝ) := r * √r

def speed (e : E) (Q V : Bodies E) :=
  √(width e Q) * (nearGap e V - ratio e Q * width e V)

def contraction (e : E) (Q V : Bodies E) := -(√(width e Q) * width e V)

def track (e : E) (z : ℝ → State E) (R : ℝ → Form) : Cut.Track where
  r := fun t => width e (z t).1
  x := fun t => ratio e (z t).1
  p := fun t => speed e (z t).1 (z t).2
  v := fun t => contraction e (z t).1 (z t).2
  rate := fun t => (scale (width e (z t).1))⁻¹
  k := fun t => scale (width e (z t).1) * (-(R t).tr) - 2 * contraction e (z t).1 (z t).2

lemma positive_through {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 T)) (h₀ : 0 < f 0)
    (hn : ∀ t ∈ Icc 0 T, f t ≠ 0) (ht : t ∈ Icc 0 T) : 0 < f t := by
  by_contra! h
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
    (show (0:ℝ) ∈ Icc (f t) (f 0) from ⟨h,h₀.le⟩)
  exact hn _ ⟨hu.1,hu.2.trans ht.2⟩ he

namespace Directed
variable (D : Directed M h T F z R e)
include D

lemma axis (ht : t ∈ Icc 0 T) : Along e (z t).1 ∧ Along e (z t).2 :=
  from_axis D.toMarked D.unit D.initial ht

lemma left_pos (ht : t ∈ Icc 0 T) : 0 < nearGap e (z t).1 := by
  have hc : ContinuousOn z (Icc 0 T) := fun _ h => (D.flow _ h).2.continuousAt.continuousWithinAt
  refine positive_through (f := fun t => nearGap e (z t).1)
    (by unfold nearGap leftGap;fun_prop) D.first ?_ ht
  intro t hh hp
  have hv : 0 < ‖leftGap (z t).1‖ := D.toMarked.positive hh |>.1
  rw [(D.axis hh).1.1,hp,zero_smul,norm_zero] at hv
  exact lt_irrefl _ hv

lemma right_pos (ht : t ∈ Icc 0 T) : 0 < farGap e (z t).1 := by
  have hc : ContinuousOn z (Icc 0 T) := fun _ h => (D.flow _ h).2.continuousAt.continuousWithinAt
  refine positive_through (f := fun t => farGap e (z t).1)
    (by unfold farGap rightGap;fun_prop) D.second ?_ ht
  intro t hh hp
  have hv : 0 < ‖rightGap (z t).1‖ := (D.toMarked.positive hh).2.1
  rw [(D.axis hh).1.2,hp,zero_smul,norm_zero] at hv
  exact lt_irrefl _ hv

lemma span_pos (ht : t ∈ Icc 0 T) : 0 < width e (z t).1 := by
  rw [width_eq];exact add_pos (D.left_pos ht) (D.right_pos ht)

lemma ratio_mem (ht : t ∈ Icc 0 T) : ratio e (z t).1 ∈ Ioo 0 1 := by
  refine ⟨div_pos (D.left_pos ht) (D.span_pos ht),(div_lt_one (D.span_pos ht)).mpr ?_⟩
  rw [width_eq];exact lt_add_of_pos_right _ (D.right_pos ht)

lemma side_eq (ht : t ∈ Icc 0 T) :
    nearGap e (z t).1 = width e (z t).1 * ratio e (z t).1 ∧
    farGap e (z t).1 = width e (z t).1 * (1-ratio e (z t).1) := by
  have he := mul_div_cancel₀ (nearGap e (z t).1) (D.span_pos ht).ne'
  exact ⟨he.symm,by rw [mul_sub,mul_one,ratio,he,width_eq,add_sub_cancel_left]⟩

lemma lengths (ht : t ∈ Icc 0 T) :
    distances (z t).1 = ((track e z R).r t * (track e z R).x t,
      (track e z R).r t * (1-(track e z R).x t),(track e z R).r t) := by
  have ha := (D.axis ht).1
  simp only [distances,ha.1,ha.2,ha.outer,norm_smul,Real.norm_of_nonneg (D.left_pos ht).le,
    Real.norm_of_nonneg (D.right_pos ht).le,Real.norm_of_nonneg (D.span_pos ht).le,
    D.unit,mul_one,track]
  rw [(D.side_eq ht).1,(D.side_eq ht).2]

end Directed

end Flat

end Edge

end ThreeBody.Release
