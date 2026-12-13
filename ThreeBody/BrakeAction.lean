module

public import ThreeBody.BrakeShrink

/-! # Finite kinetic cost and a small final chord even at a collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

def cost (D : Euler ι) (P : Path E) (T : ℝ) := sSup (P.spent D 0 '' Ioo 0 T)

def tail (P : Path E) (T t : ℝ) :=
  (‖P.x T-P.x t‖^2+‖P.y T-P.y t‖^2)/(T-t)

namespace Arc
variable (H : Arc D T P)
include H

theorem spent_mono : MonotoneOn (P.spent D 0) (Ioo 0 T) :=
  mono_open (fun _ ht => H.spent_deriv (Ioo_subset_Ico_self ht))
    (fun t _ => div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))

theorem spent_limit : Tendsto (P.spent D 0) (𝓝[<] T) (𝓝 (cost D P T)) := by
  apply MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr H.time) H.spent_mono
  refine ⟨|P.h D 0| * T,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have hh := H.nonpos (Ioo_subset_Ico_self hu) (P.x u) (P.y u)
  rw [H.radial_form (Ioo_subset_Ico_self hu)] at hh
  have hp := mul_le_mul_of_nonneg_right (neg_le_abs (P.h D 0)) hu.1.le
  have ht := mul_le_mul_of_nonneg_left hu.2.le (abs_nonneg (P.h D 0))
  unfold Path.spent
  linarith only [hp,ht,hh]

theorem radial_limit : Tendsto P.radial (𝓝[<] T) (𝓝 (cost D P T + P.h D 0*T)) := by
  have h := H.spent_limit.add ((tendsto_id.mono_left
    (nhdsWithin_le_nhds (s := Iio T) (a := T))).const_mul (P.h D 0))
  simpa only [Path.spent,id_eq,sub_add_cancel] using h

theorem chord {a b : ℝ} (ha : 0 ≤ a) (hb : b < T) (hab : a < b) :
    ‖P.x b-P.x a‖^2+‖P.y b-P.y a‖^2 ≤ 2*(b-a)*(P.spent D 0 b-P.spent D 0 a) := by
  have hi : Icc a b ⊆ Ico 0 T := fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩
  have hc := hi.trans Ico_subset_Icc_self
  exact chord_estimate hab (H.xc.mono hc) (H.yc.mono hc)
    (fun _ h => (H.spent_deriv (hi h)).continuousAt.continuousWithinAt)
    (fun t h => (H.flow t (hi (Ioo_subset_Icc_self h))).dx)
    (fun t h => (H.flow t (hi (Ioo_subset_Icc_self h))).dy)
    (fun _ h => H.spent_deriv (hi (Ioo_subset_Icc_self h)))

theorem final_chord (ht : t ∈ Ico 0 T) : tail P T t ≤ 2*(cost D P T-P.spent D 0 t) := by
  have hx := end_tendsto H.time H.xc
  have hy := end_tendsto H.time H.yc
  have hi : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := le_of_tendsto_of_tendsto
    ((((hx.sub_const (P.x t)).norm.pow 2)).add ((hy.sub_const (P.y t)).norm.pow 2))
    (((hi.sub_const t).const_mul 2).mul (H.spent_limit.sub_const (P.spent D 0 t)))
    (eventually_of_mem (Ioo_mem_nhdsLT ht.2) fun u hu => H.chord ht.1 hu.2 hu.1)
  rw [tail,div_le_iff₀ (sub_pos.mpr ht.2)]
  linarith only [hh]

theorem tail_limit : Tendsto (tail P T) (𝓝[<] T) (𝓝 0) := by
  have hu : Tendsto (fun t => 2*(cost D P T - P.spent D 0 t)) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (H.spent_limit.const_sub (cost D P T)).const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [Ioo_mem_nhdsLT H.time] with u ho
    exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr ho.2.le)
  filter_upwards [Ico_mem_nhdsLT H.time] with u ho
  exact H.final_chord ho

end Arc

end ThreeBody.Brake
