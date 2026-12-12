module

public import ThreeBody.FlightInitial
public import ThreeBody.Rigidity

/-! # Continuous endpoint tensors and a two-path comparison -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}

namespace Flight
variable (H : Flight D T P)
include H


lemma tensor_left :
    Tendsto (fun t => (P.tensor t).a) (𝓝[<] T) (𝓝 (P.tensor T).a) ∧
    Tendsto (fun t => (P.tensor t).b) (𝓝[<] T) (𝓝 (P.tensor T).b) ∧
    Tendsto (fun t => (P.tensor t).c) (𝓝[<] T) (𝓝 (P.tensor T).c) := by
  have hxx := H.xl.norm.pow 2
  have hxy : Tendsto (fun s => ⟪P.x s,P.y s⟫) (𝓝[<] T) (𝓝 ⟪P.x T,P.y T⟫) := H.xl.inner H.yl
  have hyy := H.yl.norm.pow 2
  have hi : Tendsto (fun t => (P.detGram t)⁻¹) (𝓝[<] T) (𝓝 (P.detGram T)⁻¹) :=
    ((hxx.mul hyy).sub (hxy.pow 2)).inv₀ H.end_rank.ne'
  have hl : Tendsto P.left (𝓝[<] T) (𝓝 (P.left T)) :=
    hi.smul ((hyy.smul H.xl).sub (hxy.smul H.yl))
  have hr : Tendsto P.right (𝓝[<] T) (𝓝 (P.right T)) :=
    hi.smul ((hxx.smul H.yl).sub (hxy.smul H.xl))
  exact ⟨H.vl.inner hl,H.wl.inner hl,H.wl.inner hr⟩

lemma radial_left : Tendsto P.radial (𝓝[<] T) (𝓝 (P.radial T)) :=
  (H.xl.inner H.vl).add (H.yl.inner H.wl)

lemma pair_left {x y : ℝ → E} (hx : Tendsto x (𝓝[<] T) (𝓝 (x T)))
    (hy : Tendsto y (𝓝[<] T) (𝓝 (y T))) :
    Tendsto (fun t => (P.tensor t).Q (x t) (y t)) (𝓝[<] T)
      (𝓝 ((P.tensor T).Q (x T) (y T))) := by
  obtain ⟨ha,hb,hc⟩ := H.tensor_left
  exact ((ha.mul (hx.norm.pow 2)).add ((hb.const_mul 2).mul (hx.inner hy))).add
    (hc.mul (hy.norm.pow 2))

lemma terminal_rep {x y v w : ℝ → E} (hx : Tendsto x (𝓝[<] T) (𝓝 (x T)))
    (hy : Tendsto y (𝓝[<] T) (𝓝 (y T))) (hv : Tendsto v (𝓝[<] T) (𝓝 (v T)))
    (hw : Tendsto w (𝓝[<] T) (𝓝 (w T)))
    (h : ∀ t ∈ Ioo 0 T, v t = (P.tensor t).X (x t) (y t) ∧
      w t = (P.tensor t).Y (x t) (y t)) :
    v T = (P.tensor T).X (x T) (y T) ∧ w T = (P.tensor T).Y (x T) (y T) := by
  obtain ⟨ha,hb,hc⟩ := H.tensor_left
  constructor
  · apply tendsto_nhds_unique hv
    apply ((ha.smul hx).add (hb.smul hy)).congr'
    filter_upwards [Ioo_mem_nhdsLT H.time] with u hu
    exact (h u hu).1.symm
  · apply tendsto_nhds_unique hw
    apply ((hb.smul hx).add (hc.smul hy)).congr'
    filter_upwards [Ioo_mem_nhdsLT H.time] with u hu
    exact (h u hu).2.symm

lemma end_rep : P.v T = (P.tensor T).X (P.x T) (P.y T) ∧
    P.w T = (P.tensor T).Y (P.x T) (P.y T) :=
  H.terminal_rep H.xl H.yl H.vl H.wl (fun _ h => H.fan.rep h)

lemma radial_form : (P.tensor T).Q (P.x T) (P.y T) = P.radial T := by
  rw [Form.eval_inner,Path.radial,H.end_rep.1,H.end_rep.2]

lemma end_upper (x y : E) : (P.tensor T).Q x y ≤ (‖x‖^2+‖y‖^2)/T := by
  have hi : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun _ => x) (𝓝[<] T) (𝓝 x) := tendsto_const_nhds
  have hy : Tendsto (fun _ => y) (𝓝[<] T) (𝓝 y) := tendsto_const_nhds
  apply le_of_tendsto_of_tendsto (H.pair_left hx hy)
    (tendsto_const_nhds.div hi H.time.ne')
  filter_upwards [Ioo_mem_nhdsLT H.time] with t ht
  exact H.fan.upper ht x y

lemma radial_bound : P.radial T ≤ P.I T/T := by
  rw [← H.radial_form]
  exact H.end_upper _ _

end Flight

end ThreeBody
