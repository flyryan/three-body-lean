module

public import ThreeBody.SpatialTidalOutward
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Continuous dependence along a finite regularized arc -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Advance
open Metric
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {f g : ℝ → X} {K : NNReal} {C : Set X} {d : ℝ}

def Trajectory (F : X → X) (f : ℝ → X) := ∀ t, HasDerivAt f (F (f t)) t

lemma compare (hf : Trajectory F f) (hg : Trajectory F g) (ht : 0 ≤ t)
    (hl : LipschitzOnWith K F C)
    (hc : ∀ x ∈ Icc 0 t, f x ∈ C) (hd : ∀ x ∈ Icc 0 t, g x ∈ C) :
    dist (f t) (g t) ≤ dist (f 0) (g 0) * Real.exp (K*t) := by
  have hh := dist_le_of_trajectories_ODE_of_mem (v:=fun _ => F) (s:=fun _ => C)
    (f:=f) (g:=g) (a:=0) (b:=t) (fun _ _ => hl)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x h => hc x (Ico_subset_Icc_self h))
    (fun x _ => (hg x).continuousAt.continuousWithinAt)
    (fun x _ => (hg x).hasDerivWithinAt) (fun x h => hd x (Ico_subset_Icc_self h))
    le_rfl t (right_mem_Icc.mpr ht)
  rwa [sub_zero] at hh

lemma stays (hf : Trajectory F f) (hg : Trajectory F g) (hs : 0 ≤ s)
    (hl : LipschitzOnWith K F C)
    (hc : ∀ t ∈ Icc 0 s, ∀ x, dist x (f t) ≤ d → x ∈ C)
    (hi : dist (g 0) (f 0) * Real.exp (K*s) < d) :
    dist (g s) (f s) < d := by
  have hp := (mul_nonneg dist_nonneg (exp_pos _).le).trans_lt hi
  have init := (le_mul_of_one_le_right dist_nonneg
    (Real.one_le_exp_iff.mpr (mul_nonneg (NNReal.coe_nonneg K) hs))).trans hi.le
  apply sub_pos.mp
  apply Tidal.Bounds.Arc.strict_prefix (q:=fun t => d-dist (g t) (f t)) hs (sub_nonneg.mpr init)
  · intro t _
    exact continuousAt_const.sub ((hg t).continuousAt.dist (hf t).continuousAt)
  intro t ht hb
  have hx := compare hg hf ht.1 hl (fun r hr =>
    hc r (Icc_subset_Icc_right ht.2 hr) _ (sub_nonneg.mp (hb r hr)))
    (fun r hr => hc r (Icc_subset_Icc_right ht.2 hr) _ (by rw [dist_self];exact hp.le))
  exact sub_pos.mpr ((hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg K))) dist_nonneg)).trans_lt hi)

theorem dependence [ProperSpace X] (hF : IsOpen C) (hd : ∀ x ∈ C, ContDiffAt ℝ 1 F x)
    {w : ℝ → ℝ → X} (h : ∀ᶠ a in 𝓝 u, Trajectory F (w a))
    (hc : ∀ t, w u t ∈ C) (hi : ContinuousAt (fun a => w a 0) u) (hs : 0 ≤ s) :
    ContinuousAt (fun a => w a s) u := by
  have hf := h.self_of_nhds
  have hcomp := isCompact_Icc.image_of_continuousOn
    (s:=Icc 0 s) (f:=w u) (fun t _ => (hf t).continuousAt.continuousWithinAt)
  obtain ⟨r,hr,ha⟩ := hcomp.exists_cthickening_subset_open hF (image_subset_iff.mpr
    (fun x _ => hc x))
  have hl : LocallyLipschitzOn (cthickening r (w u '' Icc 0 s)) F := by
    intro x hx
    obtain ⟨K,L,hL,hk⟩ := (hd _ (ha hx)).exists_lipschitzOnWith
    exact ⟨K,L,mem_nhdsWithin_of_mem_nhds hL,hk⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcomp.cthickening hl
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp := div_pos (lt_min he hr) (exp_pos (K*s))
  filter_upwards [h,Metric.tendsto_nhds.mp hi.tendsto _ hp] with a hg hb
  refine lt_of_lt_of_le (stays hf hg hs hK ?_ ((lt_div_iff₀ (exp_pos _)).mp hb)) (min_le_left _ _)
  intro t ht x hx
  exact mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ ht) (hx.trans (min_le_right _ _))

end Advance

end ThreeBody.Space
