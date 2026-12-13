module

public import ThreeBody.SupportTrace

/-! # The trace must diverge at an ordinary boundary arrival -/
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

lemma trace_controls (A : Axes E) (R : Form) (hu : ∀ x y : E, R.Q x y ≤ 0) :
    ‖encode R‖ ≤ -R.tr := by
  have h₁ := hu A.u 0
  have h₂ := hu 0 A.u
  have h₃ := hu A.u A.u
  have h₄ := hu A.u (-A.u)
  simp only [Form.Q,inner_neg_right,real_inner_self_eq_norm_sq,norm_neg,A.hu,
    inner_zero_left,inner_zero_right,norm_zero,zero_pow (by decide : 2 ≠ 0),
    one_pow,mul_one,mul_zero,add_zero,zero_add] at h₁ h₂ h₃ h₄
  simp only [encode,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le,Form.tr]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]

namespace Approach
variable [L.NeBot] (D : Approach M h Q T s L) [ProperSpace E]
  {z : ℝ → Bundle E} {w : ℝ → State E}

include D

theorem trace_pole (A : Axes E) (hf : M.Represents F) (hz : z 0 = origin Q)
    (H : OpenFlow (joint M F) safe T z) (hu : EqOn w (fun t => (z t).1) (Ico 0 T))
    (hw : FlowPiece (field M) regular T w)
    (G : Brake.Support F.frame T (columns F w) (fun t => decodeR (z t).2)) :
    Tendsto (fun t => -(decodeR (z t).2).tr) (𝓝[<] T) atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  have hi : ∃ t ∈ Ico 0 T, b < -(decodeR (z t).2).tr := by
    by_contra! h
    have hc : ContinuousOn w (Icc 0 T) := fun _ ht => (hw _ ht).2.continuousAt.continuousWithinAt
    let K := (w '' (Icc 0 T)) ×ˢ closedBall (0:Triple) b
    have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn hc).prod (isCompact_closedBall _ _)
    have hp : ∀ a ∈ K, safe a := by
      rintro ⟨x,y⟩ ⟨⟨t,ht,he⟩,_⟩
      change w t = x at he
      subst x
      exact (hw _ ht).1
    have hb : ∀ t ∈ Ico 0 T, z t ∈ K := by
      intro t ht
      refine ⟨⟨t,Ico_subset_Icc_self ht,hu ht⟩,?_⟩
      rw [mem_closedBall,dist_eq_norm,sub_zero]
      exact (trace_controls A _ (G.nonpos t ht)).trans (h t ht)
    obtain ⟨q,hq,hq'⟩ := extend_until D.positive (joint_smooth M F) safe_near H hk hp hb
    exact (lt_irrefl T) ((D.lifetime hf D.positive.le).mp
      ⟨q,(hq (left_mem_Ico.mpr D.positive)).trans hz,hq'⟩)
  obtain ⟨t,ht,he⟩ := hi
  filter_upwards [Ioo_mem_nhdsLT ht.2] with u hh
  exact he.le.trans (neg_le_neg (G.trace_anti A.u A.hu ht ⟨ht.1.trans hh.1.le,hh.2⟩ hh.1.le))

end Approach

end Edge

end ThreeBody.Release
