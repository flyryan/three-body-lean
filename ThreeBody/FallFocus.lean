module

public import ThreeBody.FallDeterminant
public import ThreeBody.FocusOrder

/-! # The ordered Newtonian release satisfies all scalar focus hypotheses -/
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

namespace Directed
variable (D : Directed M h T F z R e)

include D

lemma initial_p : (track e z R).p 0 = 0 := by
  simp [track,speed,D.still,nearGap,width,leftGap]

lemma initial_v : (track e z R).v 0 = 0 := by
  simp [track,contraction,D.still,width]

lemma initial_k : (track e z R).k 0 = 0 := by
  change _ * (-(R 0).tr) - 2 * (track e z R).v 0 = 0
  simp [D.initial_v,D.start,Form.tr]

lemma scale_pos (ht : t ∈ Icc 0 T) : 0 < scale (width e (z t).1) :=
  mul_pos (D.span_pos ht) (sqrt_pos.mpr (D.span_pos ht))

lemma stop : Tendsto (track e z R).k (𝓝[<] T) atTop := by
  have hc := (D.dscale D.last).continuousAt.continuousWithinAt (s := Iio T)
  have hd := (D.dv D.last).continuousAt.continuousWithinAt (s := Iio T)
  have hp := Tendsto.pos_mul_atTop (D.scale_pos D.last) hc D.pole
  exact hp.atTop_add (Tendsto.neg (Tendsto.const_mul 2 hd))

theorem focus : Cut.Focus M h T (track e z R) := by
  refine ⟨⟨D.level,D.time,D.initial_p,D.initial_v,?_,?_,?_,
    fun _ ht => inv_pos.mpr (D.scale_pos ht),fun _ ht => D.ratio_mem ht,
    fun _ ht => D.dx ht,fun _ ht => D.dp ht,fun _ ht => D.conserved ht,
    fun _ ht => D.contracting ht⟩,D.initial_k,fun _ ht => D.dk ht,D.stop⟩
  · exact fun _ ht => (D.dr ht).continuousAt.continuousWithinAt
  · exact fun _ ht => (D.dv ht).continuousAt.continuousWithinAt
  exact fun _ ht => ((D.dscale ht).continuousAt.inv₀ (D.scale_pos ht).ne').continuousWithinAt

lemma read (ht : t ∈ Icc 0 T) :
    (distances (z t).1).1 / (distances (z t).1).2.2 = (track e z R).x t := by
  have hw : 0 < (track e z R).r t := D.span_pos ht
  rw [D.lengths ht]
  exact mul_div_cancel_left₀ _ hw.ne'

lemma start_size : h * (track e z R).r 0 = Cut.V M ((track e z R).x 0) := by
  have h₀ := D.focus.conserved _ D.before
  rw [D.initial_p,D.initial_v] at h₀
  have hp := mul_pos (by norm_num : (0:ℝ)<2) M.total_pos
  have hi : Cut.kinetic M ((track e z R).x 0) 0 0 = 0 := by simp [Cut.kinetic]
  rw [hi] at h₀
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h₀.symm).resolve_left hp.ne')).symm

lemma separate (G : Directed M h S F w B f) (hne : (track e z R).x 0 ≠ (track f w B).x 0) :
    Cut.Separate (track e z R) (track f w B) T S := by
  intro t ht r hr hx hd
  have he : distances (z t).1 = distances (w r).1 := by
    rw [D.lengths (Ioc_subset_Icc_self ht),G.lengths (Ioc_subset_Icc_self hr),hx,hd]
  have h₀ := D.no_crossing G.toMarked ht hr he
  apply hne
  rw [← D.read D.before,← G.read G.before,h₀]

theorem ordered (G : Directed M h S F w B f) (hx : (track e z R).x 0 < (track f w B).x 0) :
    (track e z R).x T < (track f w B).x S :=
  Cut.focus_order D.focus G.focus (D.separate G hx.ne) hx

theorem recover (G : Directed M h S F w B f) (hx : (track e z R).x T = (track f w B).x S) :
    distances (z 0).1 = distances (w 0).1 := by
  have h₀ := Cut.unique_fraction D.focus G.focus (D.separate G) hx
  have hr : (track e z R).r 0 = (track f w B).r 0 := by
    apply mul_left_cancel₀ D.level.ne'
    rw [D.start_size,G.start_size,h₀]
  rw [D.lengths D.before,G.lengths G.before,h₀,hr]

end Directed

end Flat

end Edge

end ThreeBody.Release
