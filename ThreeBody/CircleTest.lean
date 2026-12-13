module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # A continuous map odd on a circle must vanish somewhere in any larger open disk -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ThreeBody.PlaneMap
variable {f g : ℂ → ℂ} {r : ℝ} {x y : ℂ}

lemma negative_circle (h : x ∈ sphere (0 : ℂ) r) : -x ∈ sphere (0 : ℂ) r := by
  rw [mem_sphere_zero_iff_norm,norm_neg]
  exact mem_sphere_zero_iff_norm.mp h

lemma equal_phase (hr : 0 < r) {a : ℂ → ℝ}
    (hc : ContinuousOn a (sphere (0 : ℂ) r)) :
    ∃ z ∈ sphere (0 : ℂ) r, a z = a (-z) := by
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex];norm_num
  have h := isPreconnected_sphere hd (0 : ℂ) r
  have hx : (r : ℂ) ∈ sphere (0 : ℂ) r := by
    rw [mem_sphere_zero_iff_norm,Complex.norm_real,Real.norm_of_nonneg hr.le]
  have hn : ContinuousOn (fun z => a (-z)) (sphere (0 : ℂ) r) :=
    hc.comp continuous_neg.continuousOn (fun _ hz => negative_circle hz)
  rcases le_total (a r) (a (-r)) with he|he
  · exact h.intermediate_value₂ hx (negative_circle hx) hc hn he (by simpa only [neg_neg] using he)
  exact h.intermediate_value₂ (negative_circle hx) hx hc hn (by simpa only [neg_neg] using he) he

theorem odd_zero {R : ℝ} (hr : 0 < r) (hR : r < R)
    (hc : ContinuousOn g (ball 0 R)) (ho : ∀ z ∈ sphere (0 : ℂ) r, g (-z) = -g z) :
    (0 : ℂ) ∈ g '' ball 0 R := by
  by_contra hn
  have hi : IsSimplyConnected (ball (0 : ℂ) R) := by
    have := (convex_ball (0 : ℂ) R).contractibleSpace
      ⟨0,mem_ball_self (hr.trans hR)⟩
    exact SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace ℂ :=
    .of_bases (fun _ => Metric.nhds_basis_ball)
      (fun z s hs => (convex_ball z s).isPathConnected ⟨z,mem_ball_self hs⟩)
  obtain ⟨a,ha,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hi isOpen_ball hc hn
  obtain ⟨z,hz,hd⟩ := equal_phase hr (Complex.continuous_im.comp_continuousOn
    (ha.mono (sphere_subset_ball hR)))
  have hp : Complex.exp (a (-z)) = -Complex.exp (a z) := by
    exact (he (sphere_subset_ball hR (negative_circle hz))).trans
      ((ho _ hz).trans (congrArg Neg.neg (he (sphere_subset_ball hR hz)).symm))
  have h : Complex.exp (a (-z)-a z) = -1 := by
    rw [Complex.exp_sub,hp,neg_div,div_self (Complex.exp_ne_zero _)]
  have h' := congrArg Complex.re h
  change (a z).im = (a (-z)).im at hd
  rw [Complex.exp_re,Complex.sub_im,hd,sub_self,Real.cos_zero,mul_one,Complex.neg_re,
    Complex.one_re] at h'
  exact (Real.exp_pos _).not_ge (h'.trans_le (by norm_num))

end ThreeBody.PlaneMap
