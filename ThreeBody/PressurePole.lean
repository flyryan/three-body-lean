module

public import ThreeBody.JointDrop

/-! # A finite Riccati solution cannot continue across a first lineup -/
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

lemma positive_at_end {f g : ℝ → ℝ}
    (ht : 0 < T) (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hp : ∀ t ∈ Ico 0 T, 0 < f t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t * f t) t) :
    0 < f T := by
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.le) hg
  let k := -g r
  let z := fun t => exp (k*t)*f t
  have hz (t) (h : t ∈ Ioo 0 T) :
      HasDerivAt z (exp (k*t)*k*f t + exp (k*t)*(g t*f t)) t := by
    simpa only [mul_one] using!
      (((hasDerivAt_id' t).const_mul k).exp.mul (hd t h))
  have h₀ := left_mem_Icc.mpr ht.le
  have hT := right_mem_Icc.mpr ht.le
  have hc : ContinuousOn z (Icc 0 T) := by
    unfold z
    fun_prop
  have hw : MonotoneOn z (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun t hu => (hz t hu).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t hu
    rw [(hz t hu).deriv]
    have h₁ := mul_nonneg (exp_pos (k*t)).le (mul_nonneg
      (sub_nonneg.mpr (hm (Ioo_subset_Icc_self hu))) (hp _ (Ioo_subset_Ico_self hu)).le)
    dsimp [k] at h₁ ⊢
    linarith only [h₁]
  have h₁ : 0 < z 0 := mul_pos (exp_pos _) (hp _ (left_mem_Ico.mpr ht))
  exact pos_of_mul_pos_right (h₁.trans_le (hw h₀ hT ht.le)) (exp_pos _).le

lemma gram_deriv (H : Contact M T q v) (hf : M.Represents F)
    (ht : t ∈ Ico 0 T) :
    let P := massColumns F q v; HasDerivAt P.detGram (2*(P.tensor t).tr * P.detGram t) t := by
  let P := massColumns F q v
  have G := H.arc hf
  obtain ⟨hv,hw⟩ := P.representation (G.rank _ ht) (G.still _ ht)
  have hx := (G.flow t ht).dx
  have hy := (G.flow t ht).dy
  convert! (hx.norm_sq.mul hy.norm_sq).sub ((hx.inner ℝ hy).pow 2) using 1
  rw [hv,hw]
  simp only [P,Path.detGram,Form.tr,Form.X,Form.Y,inner_add_right,inner_add_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_comm ((massColumns F q v).x t) ((massColumns F q v).y t)]
  ring

theorem stops (H : FirstContact M T q v) (hf : M.Represents F)
    {z : ℝ → Bundle E} (hz : z 0 = origin (q 0)) (G : FlowPiece (joint M F) safe S z) :
    S < T := by
  by_contra! hd
  have hu := H.toContact
  have ha := H.arc hf
  let P := massColumns F q v
  let g := fun t => 2 * (decodeR (z t).2).tr
  have hc : ContinuousOn z (Icc 0 T) :=
    fun _ ht => ((G.prefix hd _ ht).2.continuousAt.continuousWithinAt)
  have hg : ContinuousOn g (Icc 0 T) := by unfold g Form.tr decodeR;fun_prop
  have hp : ContinuousOn P.detGram (Icc 0 T) :=
    ((ha.xc.norm.pow 2).mul (ha.yc.norm.pow 2)).sub ((ha.xc.inner (𝕜 := ℝ) ha.yc).pow 2)
  have hh : 0 < P.detGram T := by
    apply positive_at_end H.time hp hg ha.rank
    intro t ht
    have he : z t = record M F q v t := (G.prefix (ht.2.le.trans hd)).same
      ((recorded hu hf).prefix ht.2) (joint_smooth M F) (hz.trans (record_zero hu F).symm)
      (right_mem_Icc.mpr ht.1.le)
    dsimp only [g]
    rw [he,record_at _ _ _ _ ht.1.le]
    exact gram_deriv hu hf (Ioo_subset_Ico_self ht)
  exact (line_iff _).mp H.line ((F.triangle_iff _).mp hh)

end Edge

end ThreeBody.Release
