module

public import ThreeBody.ShapeExponent

/-! # The normalized shape approaches equilateral at a controlled rate -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace ThreeBody
open Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t s L : ℝ} {q v : ℝ → Bodies E} {n : ℕ}

def Round.ratio (M : Masses) (n : ℕ) (Q : Bodies E) := deviation Q ^ n / M.spread Q

lemma Round.quotient_step {a i : ℝ → ℝ} {D A : ℝ}
    (ha : HasDerivAt a A t) (hi : HasDerivAt i (-2*D) t)
    (hp : 0 < a t) (he : a t ≤ 1) (hu : 0 < i t) (hn : 0 < n)
    (hv : 2*D*(1-a t)*a t ≤ (n:ℝ)*i t*A) :
    ∃ g ≤ (0:ℝ), HasDerivAt (fun u => ((1-a u)/a u)^n / i u) g t := by
  let r := fun u => (1-a u)/a u
  have hr : HasDerivAt r (-A/a t^2) t := by
    convert! (ha.const_sub 1).div ha hp.ne' using 1
    ring
  have hz : 0 ≤ r t := div_nonneg (sub_nonneg.mpr he) hp.le
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    refine ⟨_,?_,(hr.pow (n+1)).div hi hu.ne'⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    simp only [Pi.pow_apply,Nat.add_sub_cancel]
    rw [pow_succ (r t) n]
    have hm := mul_le_mul_of_nonneg_left hv (pow_nonneg hz n)
    have h : r t * a t^2 = (1-a t)*a t := by unfold r; field_simp
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    simp only [div_eq_mul_inv]
    have hx : (a t ^ 2)⁻¹ * a t ^ 2 = 1 := inv_mul_cancel₀ (sq_pos_of_pos hp).ne'
    linear_combination hm +
      (2*D*r t^n) * h - ((↑(n+1):ℝ)*r t^n*A*i t) * hx

namespace Fall
variable (H : Fall M T q v)
include H

lemma ratio_step (hl : 1 ≤ L)
    (hb : 2*M.energyOf (q 0) (v 0)*√(M.spread (q 0)) ≤ (L-1)*Sundman.kappa M)
    (hn : M.exponent L n) (ht : t ∈ Ioo 0 T) :
    ∃ g ≤ (0:ℝ), HasDerivAt (fun u => ratio M n (q u)) g t := by
  have hu := Ioo_subset_Ico_self ht
  have hq := H.rank _ hu
  have hs := H.speed t ht
  have ha : HasDerivAt (fun s => score (q s)) (Round.rate (q t) (v t)) t :=
    hasDerivWithinAt_univ.mp (score_deriv hs.hasDerivWithinAt hq)
  exact quotient_step ha (M.spread_deriv hs) (score_range hq).1 (score_range hq).2
    (Sundman.size_pos M (Sundman.ordinary_triangle M hq)) (hn.pos hl)
    ((H.later hu).shape_differential hq hl hn (H.shape_bound hl hb hu))

theorem ratio_mono (hl : 1 ≤ L)
    (hb : 2*M.energyOf (q 0) (v 0)*√(M.spread (q 0)) ≤ (L-1)*Sundman.kappa M)
    (hn : M.exponent L n) :
    AntitoneOn (fun u => ratio M n (q u)) (Ico 0 T) := by
  have hr : ContinuousOn (fun s => score (q s)) (Ico 0 T) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl|hp
    · exact (H.score_slope hu).continuousWithinAt.mono Ico_subset_Ici_self
    exact (score_deriv (H.speed _ ⟨hp,hu.2⟩).hasDerivWithinAt (H.rank _ hu)).continuousWithinAt
  have hi : ContinuousOn (fun s => M.spread (q s)) (Ico 0 T) := by
    have hc : Continuous (M.spread (E := E)) := by unfold Masses.spread Masses.relative; fun_prop
    exact hc.comp_continuousOn (H.positions.mono Ico_subset_Icc_self)
  apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
  · exact (((continuousOn_const.sub hr).div hr
      (fun _ hu => (score_range (H.rank _ hu)).1.ne')).pow n).div hi
        (fun _ hu => (Sundman.size_pos M (Sundman.ordinary_triangle M (H.rank _ hu))).ne')
  · rw [interior_Ico]
    intro u hu
    obtain ⟨g,_,h⟩ := H.ratio_step hl hb hn hu
    exact h.differentiableAt.differentiableWithinAt
  rw [interior_Ico]
  intro u hu
  obtain ⟨g,hg,h⟩ := H.ratio_step hl hb hn hu
  rwa [h.deriv]

theorem shape_decay (hn : M.exponent (M.shapeScale (q 0) (v 0)) n)
    (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) (hst : s ≤ t) :
    deviation (q t)^n*M.spread (q s) ≤ deviation (q s)^n*M.spread (q t) := by
  have h := H.ratio_mono (M.scale_ge _ _) (M.scale_bound _ _) hn hs ht hst
  exact (div_le_div_iff₀
    (Sundman.size_pos M (Sundman.ordinary_triangle M (H.rank _ ht)))
    (Sundman.size_pos M (Sundman.ordinary_triangle M (H.rank _ hs)))).mp h

end Fall
end ThreeBody
