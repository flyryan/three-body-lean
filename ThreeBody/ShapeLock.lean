module

public import ThreeBody.ShapeDrift

/-! # Equality in the fixed-shape comparison -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι} {u v : E}
variable {T t c : ℝ} {P : Path E}

namespace Euler.Path
theorem scalar_tensor (hr : 0 < P.detGram t)
    (hx : P.v t = c • P.x t) (hy : P.w t = c • P.y t) (u v : E) :
    (P.tensor t).Q u v = c*(‖u‖^2+‖v‖^2) := by
  obtain ⟨ha,hb,_,hd⟩ := P.dual hr
  simp only [Form.Q,tensor,hx,hy,real_inner_smul_left,ha,hb,hd]
  ring

theorem drift_zero (hr : 0 < P.detGram t)
    (hx : P.v t = c • P.x t) (hy : P.w t = c • P.y t) (u v : E) :
    P.drift u v t = 0 := by
  rw [drift,scalar_tensor hr hx hy]
  simp only [radial,I,hx,hy,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

end Euler.Path

namespace Flight
variable (H : Flight D T P) (B : BestShape D u v)
include H B

/-- Equality at the ordinary endpoint forces zero tangential kinetic
energy and minimum scaled potential at every earlier positive time. -/
lemma drift_locked (hz : P.drift u v T ≤ 0) (ht : t ∈ Ioo 0 T) :
    P.I t*P.energy2 t = P.radial t^2 ∧
    D.V (P.x t) (P.y t) * √(P.I t) ≤ D.V u v * √(‖u‖^2+‖v‖^2) := by
  have hd : HasDerivAt (P.drift u v) 0 t := by
    apply (hasDerivAt_const t 0).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact le_antisymm ((H.drift_le_end B hs).trans hz) (H.drift_nonneg B hs)
  exact (H.drift_estimate B ht).2 ((H.drift_deriv u v ht).unique hd).le

theorem drift_terminal (hz : P.drift u v T ≤ 0) :
    P.I T*P.energy2 T = P.radial T^2 ∧
    D.V (P.x T) (P.y T) * √(P.I T) ≤ D.V u v * √(‖u‖^2+‖v‖^2) := by
  have hs := Variational.soft_limit H.end_reg (tendsto_const_nhds (x := 0)) H.xl H.yl
  simp only [Euler.soft_zero] at hs
  have hi : Tendsto P.I (𝓝[<] T) (𝓝 (P.I T)) := (H.xl.norm.pow 2).add (H.yl.norm.pow 2)
  have hv : Tendsto P.energy2 (𝓝[<] T) (𝓝 (P.energy2 T)) :=
    (H.vl.norm.pow 2).add (H.wl.norm.pow 2)
  constructor
  · apply tendsto_nhds_unique (hi.mul hv)
    apply (H.radial_left.pow 2).congr'
    filter_upwards [Ioo_mem_nhdsLT H.time] with s h
    exact (H.drift_locked B hz h).1.symm
  apply le_of_tendsto (hs.mul hi.sqrt)
  filter_upwards [Ioo_mem_nhdsLT H.time] with s h
  exact (H.drift_locked B hz h).2

omit B in
lemma end_zero : P.drift (P.x T) (P.y T) T = 0 := by
  rw [Path.drift,H.radial_form,Path.I,sub_self]

omit B in
theorem terminal_radial (h : BestShape D (P.x T) (P.y T)) :
    P.I T*P.energy2 T = P.radial T^2 := (H.drift_terminal h H.end_zero.le).1

theorem radial_minimizes (hx : P.v T = c • P.x T) (hy : P.w T = c • P.y T) :
    D.V (P.x T) (P.y T) * √(P.I T) ≤ D.V u v * √(‖u‖^2+‖v‖^2) :=
  (H.drift_terminal B (Path.drift_zero H.end_rank hx hy u v).le).2

end Flight
end ThreeBody
