module

public import ThreeBody.SpaceFlyoutAxis
public import Mathlib.Analysis.Convex.Deriv

/-! # Two scalar estimates for bounded excursions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- Concavity with a quadratic correction on the interior.
The endpoints may themselves be singular. -/
lemma midpoint_bound {g : ℝ → ℝ} (hs : s < t) (hc : ContinuousOn g (Icc s t))
    (h : ∀ u ∈ Ioo s t, DifferentiableAt ℝ g u ∧
      ∃ a, HasDerivAt (deriv g) a u ∧ a ≤ -k) :
    (g s + g t)/2 + k*(t-s)^2/8 ≤ g ((s+t)/2) := by
  let F := fun u => g u + k/2 * u^2
  have he (u : ℝ) (hu : u ∈ Ioo s t) : HasDerivAt F (deriv g u + k*u) u := by
    have hm := (h u hu).1.hasDerivAt.add (((hasDerivAt_id' u).pow 2).const_mul (k/2))
    convert! hm using 1
    norm_num
    ring
  have hd (u : ℝ) (hu : u ∈ Ioo s t) :
      ∃ a, HasDerivAt (deriv F) a u ∧ a ≤ 0 := by
    obtain ⟨a,ha,hi⟩ := (h u hu).2
    have hh := ha.add ((hasDerivAt_id' u).const_mul k)
    refine ⟨_,hh.congr_of_eventuallyEq ?_,by linarith only [hi]⟩
    filter_upwards [isOpen_Ioo.mem_nhds hu] with b hb
    exact (he b hb).deriv
  have hf : ConcaveOn ℝ (Icc s t) F := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
    · exact hc.add (continuousOn_const.mul (continuousOn_id.pow 2))
    · rw [interior_Icc]
      exact fun u hu => (he u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      obtain ⟨_,ha,_⟩ := hd u hu
      exact ha.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro u hu
    obtain ⟨_,ha,hi⟩ := hd u hu
    exact ha.deriv.trans_le hi
  have hh := hf.2 (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le)
    (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,F] at hh
  rw [show 1/2*s+1/2*t=(s+t)/2 by ring] at hh
  linarith only [hh]

/-- If a scalar coordinate has definite sign near u, its absolute
value inherits both derivatives, with the corresponding sign. -/
lemma orientation {g : ℝ → ℝ} (hd : DifferentiableAt ℝ g t) (hp : 0 < |g t|)
    (ha : HasDerivAt (deriv g) a t) :
    DifferentiableAt ℝ (fun s => |g s|) t ∧
      ∃ c : ℝ, |c| = 1 ∧ c*g t = |g t| ∧
        HasDerivAt (deriv (fun s => |g s|)) (c*a) t := by
  have hs : ∃ c : ℝ, |c| = 1 ∧ (fun s => |g s|) =ᶠ[𝓝 t] fun s => c*g s := by
    rcases (abs_pos.mp hp).lt_or_gt with h|h
    · refine ⟨-1,by norm_num,?_⟩
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with u hu
      rw [abs_of_neg hu,neg_one_mul]
    refine ⟨1,by norm_num,?_⟩
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with u hu
    rw [abs_of_pos hu,one_mul]
  obtain ⟨c,hc,he⟩ := hs
  refine ⟨((hd.hasDerivAt.const_mul c).congr_of_eventuallyEq he).differentiableAt,
    c,hc,he.self_of_nhds.symm,?_⟩
  apply (ha.const_mul c).congr_of_eventuallyEq
  filter_upwards [eventually_eventually_nhds.mpr he] with u hu
  have hh : (fun s => |g s|) =ᶠ[𝓝 u] (fun s => c*g s) := hu
  rw [hh.deriv_eq,deriv_const_mul_field]

end Ejection
end Tidal

end ThreeBody.Space
