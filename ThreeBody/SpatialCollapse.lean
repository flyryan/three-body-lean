module

public import ThreeBody.SpatialTrap

/-! # A finite endpoint of the spatial clock forces all three bodies together -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

def tip (M : Masses) (e : ℝ) (z : ℝ → Phase) := sSup (lifetime M e z)

lemma roots_le (p : Phase) : ‖p.1‖ ≤ Real.sqrt (R p) := by
  have h₁ := r₁_nonneg p
  have h₂ := r₂_nonneg p
  have h₃ := r₃_nonneg p
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  refine ⟨Real.le_sqrt_of_sq_le ?_,Real.le_sqrt_of_sq_le ?_,Real.le_sqrt_of_sq_le ?_⟩
  · exact show r₁ p ≤ R p by unfold R; linarith only [h₂,h₃]
  · exact show r₂ p ≤ R p by unfold R; linarith only [h₁,h₃]
  exact show r₃ p ≤ R p by unfold R; linarith only [h₁,h₂]

lemma pos_zero (M : Masses) : pos M 0 = 0 := by
  have h : Q 0 = 0 := by rw [←norm_eq_zero,Q_norm,norm_zero]; norm_num
  simp [pos,h,centered,Masses.center]

namespace Run
variable (H : Run M e z) (hb : BddAbove (lifetime M e z))
include H hb

lemma terminal : Tendsto (clock M e z) atTop (𝓝 (tip M e z)) :=
  tendsto_atTop_isLUB H.increasing.monotone (isLUB_csSup ⟨0,at_zero _ _ _⟩ hb)

lemma below_tip (s : ℝ) : clock M e z s < tip M e z :=
  (H.increasing (lt_add_one s)).trans_le (le_csSup hb ⟨s+1,rfl⟩)

lemma positive_tip : 0 < tip M e z := by
  simpa only [clock_zero] using H.below_tip hb 0

lemma inertia_remaining (hs : 0 ≤ s) :
    inertia M (z s) ≤ 2 * (|e| * tip M e z - radial (z 0)) *
      (tip M e z - clock M e z s) := by
  let B := 2 * (radial (z 0) - |e| * tip M e z)
  let Y := inertia M (z s) + B * (tip M e z - clock M e z s)
  have hh : Y ≤ 0 := by
    by_contra! hy
    have hl : Tendsto (fun t => inertia M (z s) + B * (clock M e z t - clock M e z s))
        atTop (𝓝 Y) := tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((H.terminal hb).sub_const _))
    apply H.no_inertia_floor hb (half_pos hy)
    filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self hy)),eventually_ge_atTop s]
      with t ht hst
    apply ht.le.trans
    have hd := H.drop_bound (fun u => (H.below_tip hb u).le) hs hst
    unfold B
    linarith only [hd]
  unfold Y B at hh
  linarith only [hh]

theorem inertia_zero : Tendsto (fun s => inertia M (z s)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun s => (H.valid s).inertia_nonneg)
    ((eventually_ge_atTop 0).mono fun _ hs => H.inertia_remaining hb hs)
  simpa only [sub_self,mul_zero] using ((H.terminal hb).const_sub (tip M e z)).const_mul
    (2 * (|e| * tip M e z - radial (z 0)))

theorem perimeter_zero : Tendsto (fun s => R (z s)) atTop (𝓝 0) := by
  have hh := (((H.inertia_zero hb).const_mul 3).div_const (smallMass M)).sqrt
  rw [mul_zero,zero_div,Real.sqrt_zero] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => R_nonneg _) _ hh
  exact Eventually.of_forall fun s =>
    Real.le_sqrt_of_sq_le ((le_div_iff₀' (small_pos M)).mpr (H.valid s).below)

theorem collapse : Tendsto (fun s => pos M (z s)) atTop (𝓝 0) := by
  have hz : Tendsto (fun s => (z s).1) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun u => roots_le (z u))
    simpa only [Real.sqrt_zero] using (H.perimeter_zero hb).sqrt
  have ha : Tendsto (fun s => ((z s).1,(0:Bodies U))) atTop (𝓝 (0:Phase)) :=
    hz.prodMk_nhds tendsto_const_nhds
  have hh := ((pos_continuous M).tendsto 0).comp ha
  rw [pos_zero] at hh
  exact hh

end Run

end ThreeBody.Space
