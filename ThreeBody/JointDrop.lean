module

public import ThreeBody.JointField

/-! # An ordinary fall carries the joint first-order system -/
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

open Sundman

lemma tensor_cont {α : Type*} [Fintype α] {D : Euler α} {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] {P : Path B}
    (H : Dynamics D 0 1 P t) (h : 0 < P.detGram t) :
    ContinuousAt (fun s => encode (P.tensor s)) t := by
  have ha := H.dx.continuousAt
  have hb := H.dy.continuousAt
  have hc := ha.inner (𝕜 := ℝ) hb
  have hd : ContinuousAt (fun s => (P.detGram s)⁻¹) t :=
    (((ha.norm.pow 2).mul (hb.norm.pow 2)).sub (hc.pow 2)).inv₀ h.ne'
  have hl : ContinuousAt P.left t := hd.smul (((hb.norm.pow 2).smul ha).sub (hc.smul hb))
  have hr : ContinuousAt P.right t := hd.smul (((ha.norm.pow 2).smul hb).sub (hc.smul ha))
  exact (H.dv.continuousAt.inner (𝕜 := ℝ) hl).prodMk
    ((H.dw.continuousAt.inner (𝕜 := ℝ) hl).prodMk (H.dw.continuousAt.inner (𝕜 := ℝ) hr))

lemma pair_cont (H : Contact M T q v) (hf : M.Represents F) (ht : t ∈ Ico 0 T) :
    ContinuousAt (pair F q v) t :=
  ((H.speed t ht).continuousAt.prodMk (H.newton t ht).continuousAt).prodMk
    (tensor_cont ((H.arc hf).flow _ ht) ((H.arc hf).rank _ ht))

lemma pair_deriv (H : Contact M T q v) (hf : M.Represents F) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (pair F q v) (joint M F (pair F q v t)) t := by
  have h := (H.arc hf).fan.jet ht
  rw [Euler.matrix_zero] at h
  have ha := Ioo_subset_Ico_self ht
  exact ((H.speed _ ha).prodMk (H.newton _ ha)).prodMk (h.da.prodMk (h.db.prodMk h.dc))

def record (M : Masses) (F : Gaps) (q v : ℝ → Bodies E) :=
  tangentStart (pair F q v) (joint M F (pair F q v 0))

lemma record_at (M : Masses) (F : Gaps) (q v : ℝ → Bodies E) (ht : 0 ≤ t) :
    record M F q v t = pair F q v t := tangentStart_eq _ _ ht

lemma record_zero (H : Contact M T q v) (F : Gaps) :
    record M F q v 0 = origin (q 0) :=
  (record_at M F q v le_rfl).trans (pair_zero H F)

set_option maxHeartbeats 600000 in
theorem recorded (H : Contact M T q v) (hf : M.Represents F) :
    OpenFlow (joint M F) safe T (record M F q v) := by
  have ha := left_mem_Ico.mpr H.time
  have hb : safe (pair F q v 0) := ordinary_triangle M (H.rank 0 ha)
  have hc := (pair_cont H hf ha).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hd := (joint_smooth M F _ hb).continuousAt.tendsto.comp hc
  intro t ht
  rw [record_at _ _ _ _ ht.1]
  exact ⟨ordinary_triangle M (H.rank _ ht),
    tangent_deriv (f := pair F q v) (g := fun s => joint M F (pair F q v s))
      H.time hc hd (fun _ h => pair_deriv H hf h) ht⟩

end Edge

end ThreeBody.Release
