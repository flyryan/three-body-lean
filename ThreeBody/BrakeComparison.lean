module

public import ThreeBody.BrakeEndpoint

/-! # An increasing comparison for two falling triangles on a common clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

/-- The terms are paired so that both have zero limit at a common end. -/
def difference (P Q : Path E) (t : ℝ) :=
  P.radial t - (P.tensor t).Q (Q.x t) (Q.y t)

def symmetric (P Q : Path E) (t : ℝ) := difference P Q t + difference Q P t

def loss (D : Euler ι) (P Q : Path E) (t : ℝ) :=
  D.defect (P.x t) (P.y t) (Q.x t) (Q.y t) + residual P Q t

namespace Arc
variable (H : Arc D T P) (G : Arc D T Q)
include H G

lemma loss_nonneg (ht : t ∈ Ico 0 T) : 0 ≤ loss D P Q t :=
  add_nonneg (D.defect_nonneg (H.regular ht) (G.regular ht))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma zero_loss (ht : t ∈ Ico 0 T) (hz : loss D P Q t = 0) : Locked D P Q t := by
  have hn := D.defect_nonneg (H.regular ht) (G.regular ht)
  unfold loss residual at hz
  obtain ⟨hd,hr⟩ := (add_eq_zero_iff_of_nonneg hn
    (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hz
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hr
  exact ⟨D.lengths_eq (H.regular ht) (G.regular ht) hd.le,
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h₁))).symm,
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h₂))).symm⟩

lemma difference_cont (ht : t ∈ Ico 0 T) : ContinuousAt (difference P Q) t :=
  (H.radial_deriv ht).continuousAt.sub
    (tensor_continuous (H.flow t ht) (H.rank t ht) (G.flow t ht).dx.continuousAt
      (G.flow t ht).dy.continuousAt)

theorem symmetric_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (symmetric P Q) (loss D P Q t + loss D Q P t) t := by
  have hu := Ioo_subset_Ico_self ht
  have ha := (H.fan.jet ht).pair (G.flow t hu).dx (G.flow t hu).dy
  have hb := (G.fan.jet ht).pair (H.flow t hu).dx (H.flow t hu).dy
  have hp := H.speed hu
  have hq := G.speed hu
  unfold Path.energy2 at hp hq
  convert! ((H.radial_deriv hu).sub ha).add ((G.radial_deriv hu).sub hb) using 1
  simp only [Euler.matrix_zero,loss,Euler.defect,residual,Form.flow_eval,norm_sub_sq_real]
  linarith only [hp,hq]

theorem symmetric_mono : MonotoneOn (symmetric P Q) (Ico 0 T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
  · exact fun _ ht =>
      ((H.difference_cont G ht).add (G.difference_cont H ht)).continuousWithinAt
  · rw [interior_Ico]
    exact fun _ hu => (H.symmetric_deriv G hu).differentiableAt.differentiableWithinAt
  rw [interior_Ico]
  intro u hu
  rw [(H.symmetric_deriv G hu).deriv]
  exact add_nonneg (H.loss_nonneg G (Ioo_subset_Ico_self hu))
    (G.loss_nonneg H (Ioo_subset_Ico_self hu))

theorem common_end (hm : Match P T Q T) (ht : t ∈ Ico 0 T) : symmetric P Q t ≤ 0 := by
  have hh : Tendsto (symmetric P Q) (𝓝[<] T) (𝓝 0) := by
    have hw := (H.end_difference G hm).add (G.end_difference H hm.symm)
    rw [add_zero] at hw
    exact hw
  apply ge_of_tendsto hh
  filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
  exact H.symmetric_mono G ht ⟨ht.1.trans hu.1.le,hu.2⟩ hu.1.le

theorem rigid (hm : Match P T Q T) (h₀ : 0 ≤ symmetric P Q 0) (ht : t ∈ Ioo 0 T) :
    Locked D P Q t := by
  have hd : HasDerivAt (symmetric P Q) 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have hw := Ioo_subset_Ico_self hu
    exact le_antisymm (H.common_end G hm hw) (h₀.trans (H.symmetric_mono G H.start hw hu.1.le))
  have he := (H.symmetric_deriv G ht).unique hd
  have hw := Ioo_subset_Ico_self ht
  exact H.zero_loss G hw ((add_eq_zero_iff_of_nonneg
    (H.loss_nonneg G hw) (G.loss_nonneg H hw)).mp he).1

end Arc

end ThreeBody.Brake
