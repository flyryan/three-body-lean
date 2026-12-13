module

public import ThreeBody.ShapeComparison

/-! # A comparison valid at every energy and for arbitrary masses -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι} {u v : E}
variable {T t : ℝ} {P : Path E}

def Euler.Path.drift (P : Path E) (u v : E) (t : ℝ) :=
  (‖u‖^2+‖v‖^2)*P.radial t - P.I t*(P.tensor t).Q u v

def Euler.Path.driftRate (P : Path E) (D : Euler ι) (u v : E) (t : ℝ) :=
  (‖u‖^2+‖v‖^2)*(P.energy2 t-D.V (P.x t) (P.y t)) -
    (2*P.radial t*(P.tensor t).Q u v -
      P.I t*(‖(P.tensor t).X u v‖^2 + ‖(P.tensor t).Y u v‖^2 +
        (D.force (P.x t) (P.y t)).Q u v))

namespace Flight
variable (H : Flight D T P)
include H

lemma positive_size (ht : t ∈ Ioc 0 T) : 0 < P.I t := by
  have hh := H.rank t ht
  have hx : 0 < ‖P.x t‖^2 := by
    by_contra! hn
    unfold Path.detGram at hh
    linarith only [hh,mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg ‖P.y t‖),
      sq_nonneg ⟪P.x t,P.y t⟫]
  exact add_pos_of_pos_of_nonneg hx (sq_nonneg _)

lemma drift_deriv (u v : E) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (P.drift u v) (P.driftRate D u v t) t := by
  have hd := (H.fan.jet ht).fixed u v
  have hg := (H.flow t ht).inertia
  convert! ((H.radial_deriv ht).const_mul (‖u‖^2+‖v‖^2)).sub (hg.mul hd) using 1
  rw [Path.driftRate,Euler.matrix_zero,H.speed ht]
  ring

variable (B : BestShape D u v)
include B

lemma drift_estimate (ht : t ∈ Ioo 0 T) :
    0 ≤ P.driftRate D u v t ∧
    (P.driftRate D u v t ≤ 0 →
      P.I t*P.energy2 t = P.radial t^2 ∧
      D.V (P.x t) (P.y t) * Real.sqrt (P.I t) ≤
        D.V u v * Real.sqrt (‖u‖^2+‖v‖^2)) := by
  have hi := H.positive_size (Ioo_subset_Ioc_self ht)
  have hj := B.pos
  obtain ⟨hf,he⟩ := B.force (H.regular ht) hi
  change (‖u‖^2+‖v‖^2)*D.V (P.x t) (P.y t) ≤
    P.I t * (D.force (P.x t) (P.y t)).Q u v at hf
  have hg : 0 ≤ (‖u‖^2+‖v‖^2)*P.energy2 t - 2*P.radial t*(P.tensor t).Q u v +
      P.I t*(‖(P.tensor t).X u v‖^2 + ‖(P.tensor t).Y u v‖^2) := by
    apply le_of_mul_le_mul_left _ hi
    linarith only [mul_le_mul_of_nonneg_left (P.kinetic_gap hi) hj.le,
      (P.tensor t).tensor_square u v hi (P.radial t)]
  unfold Path.driftRate
  refine ⟨by linarith only [hg,hf],fun hn => ⟨?_,he ?_⟩⟩
  · refine le_antisymm ?_ (P.kinetic_gap hi)
    apply le_of_mul_le_mul_left _ hj
    linarith only [mul_le_mul_of_nonneg_left hn hi.le,mul_le_mul_of_nonneg_left hf hi.le,
      (P.tensor t).tensor_square u v hi (P.radial t)]
  · change P.I t * _ ≤ _
    linarith only [hg,hn]

theorem drift_mono : MonotoneOn (P.drift u v) (Ioo 0 T) :=
  mono_open (fun _ ht => H.drift_deriv u v ht) (fun _ ht => (H.drift_estimate B ht).1)

theorem drift_nonneg (ht : t ∈ Ioo 0 T) : 0 ≤ P.drift u v t := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := ((hi.const_mul (P.h D T)).sub H.spent_start).const_mul (‖u‖^2+‖v‖^2)
  rw [mul_zero,sub_zero,mul_zero] at hl
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT ht.1] with a ha
  have hs : a ∈ Ioo 0 T := ⟨ha.1,ha.2.trans ht.2⟩
  apply le_trans _ (H.drift_mono B hs ht ha.2.le)
  have hh : P.I a * (P.tensor a).Q u v ≤ (‖u‖^2+‖v‖^2)*(2*P.spent D T a) := by
    refine (mul_le_mul_of_nonneg_left (H.fan.upper hs u v)
      (H.positive_size (Ioo_subset_Ioc_self hs)).le).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ ha.1]
    linarith only [mul_le_mul_of_nonneg_left (H.initial_chord (Ioo_subset_Ioc_self hs)) B.pos.le]
  simp only [id_eq,Path.drift,Path.spent] at hh ⊢
  linarith only [hh]

theorem drift_le_end (ht : t ∈ Ioo 0 T) : P.drift u v t ≤ P.drift u v T := by
  have hi := (H.xl.norm.pow 2).add (H.yl.norm.pow 2)
  have hc := H.pair_left (tendsto_const_nhds (x := u)) (tendsto_const_nhds (x := v))
  have hl : Tendsto (P.drift u v) (𝓝[<] T) (𝓝 (P.drift u v T)) :=
    (H.radial_left.const_mul _).sub (hi.mul hc)
  apply ge_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsLT ht.2] with a ha
  exact H.drift_mono B ht ⟨ht.1.trans ha.1,ha.2⟩ ha.1.le

end Flight
end ThreeBody
