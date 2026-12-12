module

public import ThreeBody.PhysicalArc

/-! # Direct collision arcs at arbitrary energy, in the outgoing time convention -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}

open Variational (soft_limit)

/-- Read the path backward for collapse. Full rank is imposed at every
positive time including the prescribed triangle. Velocities have limits at
the regular end. There is no energy, angular momentum or action assumption. -/
structure Flight (D : Euler ι) (T : ℝ) (P : Path E) : Prop where
  time : 0 < T
  x0 : P.x 0 = 0
  y0 : P.y 0 = 0
  xc : ContinuousOn P.x (Icc 0 T)
  yc : ContinuousOn P.y (Icc 0 T)
  vl : Tendsto P.v (𝓝[<] T) (𝓝 (P.v T))
  wl : Tendsto P.w (𝓝[<] T) (𝓝 (P.w T))
  flow : ∀ t ∈ Ioo 0 T, Dynamics D 0 1 P t
  rank : ∀ t ∈ Ioc 0 T, 0 < P.detGram t

namespace Euler.Path

def h (P : Path E) (D : Euler ι) (t : ℝ) := P.energy2 t/2 - D.V (P.x t) (P.y t)
def spent (P : Path E) (D : Euler ι) (T t : ℝ) := P.radial t - P.h D T*t
def valueAt (P : Path E) (D : Euler ι) (T : ℝ) := 2*P.radial T - 3*P.h D T*T

lemma end_h {F : Type*} {l : Filter F} {x y v w : F → E}
    (hx : Tendsto x l (𝓝 (P.x T))) (hy : Tendsto y l (𝓝 (P.y T)))
    (hv : Tendsto v l (𝓝 (P.v T))) (hw : Tendsto w l (𝓝 (P.w T)))
    (hr : D.Regular (P.x T) (P.y T)) :
    Tendsto (fun s => (‖v s‖^2+‖w s‖^2)/2-D.V (x s) (y s)) l (𝓝 (P.h D T)) := by
  have hs := soft_limit hr (tendsto_const_nhds (x := 0)) hx hy
  simp only [Euler.soft_zero] at hs
  exact ((((hv.norm.pow 2).add (hw.norm.pow 2)).div_const 2).sub hs)

end Euler.Path

namespace Flight
variable (H : Flight D T P)
include H

lemma end_rank : 0 < P.detGram T := H.rank _ (right_mem_Ioc.mpr H.time)

lemma end_reg : D.Regular (P.x T) (P.y T) := regular_rank H.end_rank

lemma regular (ht : t ∈ Ioo 0 T) : D.Regular (P.x t) (P.y t) :=
  regular_rank (H.rank t (Ioo_subset_Ioc_self ht))

lemma xl : Tendsto P.x (𝓝[<] T) (𝓝 (P.x T)) := end_tendsto H.time H.xc
lemma yl : Tendsto P.y (𝓝[<] T) (𝓝 (P.y T)) := end_tendsto H.time H.yc

lemma hr (ht : t ∈ Ioo 0 T) : P.h D t = P.h D T := by
  have h (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (P.h D) 0 s := by
    have he := ((H.flow s hs).energy).div_const 2
    simp only [one_mul,Euler.soft_zero,zero_div] at he
    apply he.congr_of_eventuallyEq
    exact Eventually.of_forall fun r => by unfold Path.h; ring
  apply tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[<] T))
  apply (Path.end_h H.xl H.yl H.vl H.wl H.end_reg).congr'
  filter_upwards [Ioo_mem_nhdsLT H.time] with s hs
  exact const_open h hs ht

lemma speed (ht : t ∈ Ioo 0 T) :
    P.energy2 t = 2*(D.V (P.x t) (P.y t) + P.h D T) := by
  have h := H.hr ht
  unfold Path.h at h ⊢
  linarith only [h]

lemma radial_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt P.radial (D.V (P.x t) (P.y t)+2*P.h D T) t := by
  convert! (H.flow t ht).radial using 1
  rw [Dynamics.rate,Euler.matrix_zero,D.force_self (H.regular ht),H.speed ht]
  ring

lemma spent_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (P.spent D T) (P.energy2 t/2) t := by
  convert! (H.radial_deriv ht).sub ((hasDerivAt_id' t).const_mul (P.h D T)) using 1
  rw [H.speed ht]
  ring

lemma spent_left : Tendsto (P.spent D T) (𝓝[<] T) (𝓝 (P.spent D T T)) :=
  ((H.xl.inner H.vl).add (H.yl.inner H.wl)).sub
    ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _)

lemma spent_mono : MonotoneOn (P.spent D T) (Ioo 0 T) :=
  mono_open (fun _ ht => H.spent_deriv ht)
    (fun t _ => div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))

lemma inertia_cont : ContinuousOn P.I (Icc 0 T) :=
  (H.xc.norm.pow 2).add (H.yc.norm.pow 2)

lemma inertia_zero : P.I 0 = 0 := by simp [Path.I,H.x0,H.y0]

lemma inertia_slope (ht : t ∈ Ioo 0 T) :
    ∃ a ∈ Ioo 0 t, 2*P.spent D T a*t = P.I t-P.h D T*t^2 := by
  let f (u : ℝ) := P.I u-P.h D T*u^2
  have hc : ContinuousOn f (Icc 0 T) :=
    H.inertia_cont.sub (continuousOn_const.mul (continuousOn_id.pow 2))
  have hd (a : ℝ) (ha : a ∈ Ioo 0 t) : HasDerivAt f (2*P.spent D T a) a := by
    convert! (H.flow a ⟨ha.1,ha.2.trans ht.2⟩).inertia.sub
      (((hasDerivAt_id' a).pow 2).const_mul (P.h D T)) using 1
    norm_num [Path.spent]
    ring
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope f (fun a => 2*P.spent D T a) ht.1
    (hc.mono (Icc_subset_Icc_right ht.2.le)) hd
  have hf : f 0 = 0 := by simp [f,H.inertia_zero]
  rw [hf,sub_zero,sub_zero,eq_div_iff ht.1.ne'] at he
  exact ⟨a,ha,he⟩

lemma low (ht : t ∈ Ioo 0 T) : -(P.h D T*t)/2 ≤ P.spent D T t := by
  obtain ⟨a,ha,he⟩ := H.inertia_slope ht
  have hm := H.spent_mono ⟨ha.1,ha.2.trans ht.2⟩ ht ha.2.le
  have hi : 0 ≤ P.I t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ ht.1
  linarith only [he,hi,mul_le_mul_of_nonneg_right hm ht.1.le]

end Flight

end ThreeBody
