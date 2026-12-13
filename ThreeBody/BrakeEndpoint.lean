module

public import ThreeBody.BrakeGauge

/-! # The terminal comparison vanishes without evaluating a singular tensor -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

/-- Equal Gram matrices, including the size. No orientation is fixed. -/
def Match (P : Path E) (T : ℝ) (Q : Path E) (S : ℝ) :=
  ∀ R : Form, R.Q (P.x T) (P.y T) = R.Q (Q.x S) (Q.y S)

lemma Match.symm (h : Match P T Q S) : Match Q S P T := fun R => (h R).symm

/-- This uses the tensor of P to measure two positions of Q. -/
def change (P Q : Path E) (T t : ℝ) :=
  gauge (P.tensor t) (Q.x T) (Q.y T) - gauge (P.tensor t) (Q.x t) (Q.y t)

namespace Arc
variable (H : Arc D T P) (G : Arc D T Q)
include H G

lemma small_change : Tendsto (change P Q T) (𝓝[<] T) (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hl : Tendsto (fun s => √(tail Q T s)) (𝓝[<] T) (𝓝 0) := by
    simpa only [sqrt_zero] using G.tail_limit.sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards [Ioo_mem_nhdsLT H.time] with u hu
  rw [Real.dist_eq,sub_zero,change]
  apply le_trans (gauge_difference (H.nonpos (Ioo_subset_Ico_self hu)) _ _ _ _)
  apply sqrt_le_sqrt
  have hw := H.fan.lower hu (Q.x T-Q.x u) (Q.y T-Q.y u)
  rw [neg_div] at hw
  exact neg_le.mp hw

theorem end_difference (hm : Match P T Q T) :
    Tendsto (fun u => P.radial u - (P.tensor u).Q (Q.x u) (Q.y u)) (𝓝[<] T) (𝓝 0) := by
  let l := cost D P T + P.h D 0*T
  have ha : Tendsto (fun u => gauge (P.tensor u) (P.x u) (P.y u)) (𝓝[<] T) (𝓝 (√(-l))) := by
    apply H.radial_limit.neg.sqrt.congr'
    filter_upwards [Ico_mem_nhdsLT H.time] with u hu
    rw [gauge,H.radial_form hu]
  have hb : Tendsto (fun u => gauge (P.tensor u) (Q.x u) (Q.y u)) (𝓝[<] T) (𝓝 (√(-l))) := by
    have hw := (ha.add (H.small_change H)).sub (H.small_change G)
    rw [add_zero,sub_zero] at hw
    apply hw.congr'
    filter_upwards with u
    unfold change gauge
    rw [hm (P.tensor u)]
    ring
  have h := (hb.pow 2).sub (ha.pow 2)
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [Ico_mem_nhdsLT H.time] with u hu
  rw [gauge_sq (H.nonpos hu),gauge_sq (H.nonpos hu),H.radial_form hu]
  ring

end Arc

end ThreeBody.Brake
