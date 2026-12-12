module

public import ThreeBody.FlightEnd
public import ThreeBody.Similarity

/-! # Velocity rigidity on a common clock at arbitrary energies -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


def balance (D : Euler ι) (P Q : Path E) (T t : ℝ) :=
  comparison P Q P.radial Q.radial t + 6*(P.h D T-Q.h D T)*t

namespace Flight
variable (H : Flight D T P) (G : Flight D T Q)
include H G

lemma balance_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (balance D P Q T)
      (D.defect (P.x t) (P.y t) (Q.x t) (Q.y t) + residual P Q t) t := by
  have hp := H.radial_deriv ht
  have hq := G.radial_deriv ht
  have hg := (H.fan.jet ht).pair (G.flow t ht).dx (G.flow t ht).dy
  have he := G.speed ht
  unfold Path.energy2 at he
  convert! (((hq.const_mul 4).sub (hp.const_mul 3)).sub hg).add
    ((hasDerivAt_id' t).const_mul (6*(P.h D T-Q.h D T))) using 1
  simp only [Euler.matrix_zero,Euler.defect,residual,Form.flow_eval,norm_sub_sq_real]
  linarith only [he]

lemma balance_mono : MonotoneOn (balance D P Q T) (Ioo 0 T) :=
  mono_open (fun _ ht => H.balance_deriv G ht)
    (fun _ ht => add_nonneg (D.defect_nonneg (H.regular ht) (G.regular ht))
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma balance_nonneg (ht : t ∈ Ioo 0 T) : 0 ≤ balance D P Q T t := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := ((G.spent_start.const_mul 2).sub (H.spent_start.const_mul 3)).add
    (hi.const_mul (3*P.h D T-2*Q.h D T))
  simp only [mul_zero,sub_zero,add_zero,id_eq] at hl
  apply le_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT ht.1] with a ha
  have hs : a ∈ Ioo 0 T := ⟨ha.1,ha.2.trans ht.2⟩
  apply le_trans _ (H.balance_mono G hs ht ha.2.le)
  have hu : (P.tensor a).Q (Q.x a) (Q.y a) ≤ 2*Q.spent D T a := by
    apply (H.fan.upper hs _ _).trans
    rw [div_le_iff₀ ha.1]
    have hq := G.initial_chord (Ioo_subset_Ioc_self hs)
    unfold Path.I at hq
    linarith only [hq]
  unfold balance comparison Path.spent
  unfold Path.spent at hu
  linarith only [hu]

lemma balance_le_end (ht : t ∈ Ioo 0 T) : balance D P Q T t ≤ balance D P Q T T := by
  have hi : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (balance D P Q T) (𝓝[<] T) (𝓝 (balance D P Q T T)) :=
    (((G.radial_left.const_mul 4).sub (H.radial_left.const_mul 3)).sub
      (H.pair_left G.xl G.yl)).add (hi.const_mul _)
  apply ge_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsLT ht.2] with a ha
  exact H.balance_mono G ht ⟨ht.1.trans ha.1,ha.2⟩ ha.1.le

lemma end_nonneg : 0 ≤ balance D P Q T T := by
  obtain ⟨t,h1,h2⟩ := exists_between H.time
  exact (H.balance_nonneg G ⟨h1,h2⟩).trans (H.balance_le_end G ⟨h1,h2⟩)

lemma locked (hz : balance D P Q T T ≤ 0) (ht : t ∈ Ioo 0 T) : Locked D P Q t := by
  have hd : HasDerivAt (balance D P Q T) 0 t := by
    apply (hasDerivAt_const t 0).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact le_antisymm ((H.balance_le_end G hs).trans hz) (H.balance_nonneg G hs)
  have hh := (H.balance_deriv G ht).unique hd
  have hn := D.defect_nonneg (H.regular ht) (G.regular ht)
  unfold residual at hh
  obtain ⟨hdef,hsq⟩ := (add_eq_zero_iff_of_nonneg hn
    (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hh
  obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq
  exact ⟨D.lengths_eq (H.regular ht) (G.regular ht) hdef.le,
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))).symm,
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))).symm⟩

lemma end_locked (hz : balance D P Q T T ≤ 0) : Locked D P Q T := by
  have h := H.terminal_rep G.xl G.yl G.vl G.wl (fun _ ht =>
    ⟨(H.locked G hz ht).first,(H.locked G hz ht).second⟩)
  refine ⟨fun i => ?_,h.1,h.2⟩
  apply tendsto_nhds_unique (G.xl.add (G.yl.const_smul (D.z i))).norm
  apply (H.xl.add (H.yl.const_smul (D.z i))).norm.congr'
  filter_upwards [Ioo_mem_nhdsLT H.time] with s hs
  exact ((H.locked G hz hs).lengths i).symm

theorem velocity_unique (hx : Q.x T = P.x T) (hy : Q.y T = P.y T) :
    Q.v T = P.v T ∧ Q.w T = P.w T := by
  have hz : balance D P Q T T + balance D Q P T T = 0 := by
    unfold balance comparison
    rw [hx,hy,H.radial_form,← hx,← hy,G.radial_form]
    ring
  have h := H.end_locked G (by linarith only [hz,G.end_nonneg H])
  rw [h.first,h.second,hx,hy,← H.end_rep.1,← H.end_rep.2]
  exact ⟨rfl,rfl⟩

end Flight

end ThreeBody
