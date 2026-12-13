module

public import ThreeBody.EarlyCollapse

/-! # A dimensionless input test for two direct launches

The test uses only the masses, the initial size and the desired energy.
It applies in particular to scalene triangles with unequal masses.
-/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody
open Sundman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
namespace Placement
variable (M : Masses) (x : Placement E) {C : Arc} {θ H : ℝ}

theorem below_at_peak (hc : C.k = kappa M) (hi : √(M.spread x.val) < C.radius π) :
    energy M x (C.elapsed π) < C.e := by
  have ht := C.elapsed_pos pi_pos
  obtain ⟨V,hV,_⟩ := physical_time M x.property 0 ht
  rw [at_time M hV]
  by_contra! hn
  have h := hV.at_angle hc hn (show π ∈ Ioo 0 (2*π) by
    constructor <;> linarith only [pi_pos]) rfl
  have hh := pow_lt_pow_left₀ hi (sqrt_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_sqrt (size_pos M x).le] at hh
  exact hh.not_ge h.1

theorem separated (b : E) (hc : C.k = kappa M) (hθ : θ ∈ Ioo 0 π)
    (hi : √(M.spread x.val) ≤ C.radius θ) :
    ∃ (s u : ℝ) (V W : Bodies E), s ≤ C.elapsed θ ∧ C.period-C.elapsed θ ≤ u ∧
      s < u ∧ V ≠ W ∧ Collapse M x.val b s V ∧ Collapse M x.val b u W ∧
      M.energyOf x.val V = C.e ∧ M.energyOf x.val W = C.e := by
  have hθ' : θ ∈ Ioo 0 (2*π) := ⟨hθ.1,by linarith only [hθ.2,pi_pos]⟩
  have hp : √(M.spread x.val) < C.radius π :=
    hi.trans_lt (C.radius_mono (Ioo_subset_Icc_self hθ) (right_mem_Icc.mpr pi_pos.le) hθ.2)
  have hl := below_at_peak M x hc hp
  obtain ⟨s,u,hs,hs',hu',h₁,h₂⟩ := straddle M x (C.elapsed_pos pi_pos) C.neg hl
  have hsu := hs'.trans hu'
  obtain ⟨V,W,hne,hV,hW,hv,hw⟩ := realize M x b hs hsu h₁ h₂
  have hI := pow_le_pow_left₀ (sqrt_nonneg _) hi 2
  rw [sq_sqrt (size_pos M x).le] at hI
  have ht := C.elapsed_strict (Ioo_subset_Icc_self hθ')
    (show π ∈ Icc 0 (2*π) by constructor <;> linarith only [pi_pos]) hθ.2
  refine ⟨s,u,V,W,?_,?_,hsu,hne,hV,hW,hv,hw⟩
  · exact (hV.excluded_interval hc hv.ge hθ hI).resolve_right
      (by linarith only [hs',ht,C.half_period])
  exact (hW.excluded_interval hc hw.ge hθ hI).resolve_left (hu'.not_ge ∘ fun h => h.trans ht.le)

/-- A guaranteed interval, with no implicit reference to the unknown
minimum of the energy curve. -/
theorem two_by_size (b : E) (h : 0 < H) (hr : H*√(M.spread x.val) < kappa M) :
    ∃ (s u : ℝ) (V W : Bodies E), s < u ∧ V ≠ W ∧
      Collapse M x.val b s V ∧ Collapse M x.val b u W ∧
      M.energyOf x.val V = -H ∧ M.energyOf x.val W = -H := by
  let C := Arc.reference M h
  have hp : √(M.spread x.val) < C.radius π := by
    rw [Arc.ref_peak,lt_div_iff₀ h,mul_comm]
    exact hr
  have hf := below_at_peak M x (Arc.ref_k M h) hp
  have hl := (minimizes M x).2.2 _ (C.elapsed_pos pi_pos)
  obtain ⟨s,u,V,W,hs,hu,hv⟩ := two_launches M x b
    ⟨(hl.trans_lt hf).trans_eq (Arc.ref_energy M h),neg_neg_of_pos h⟩
  exact ⟨s,u,V,W,hs.trans hu,hv⟩

theorem upper_bound : leastEnergy M x ≤ -(kappa M / √(M.spread x.val)) := by
  have hp := sqrt_pos.mpr (size_pos M x)
  by_contra! hn
  obtain ⟨H,h₁,h₂⟩ := exists_between (neg_lt.mpr hn)
  have h := (neg_pos.mpr (minimizes M x).2.1).trans h₁
  obtain ⟨s,_,V,_,_,_,hV,_,he,_⟩ := two_by_size M x 0 h ((lt_div_iff₀ hp).mp h₂)
  have hl := ((minimizes M x).2.2 s hV.due).trans_eq ((at_time M hV).trans he)
  linarith only [hl,h₁]

end Placement

/-- In the fixed dimensionless range there is exactly one direct launch
before a quarter reference period, at least one after three quarters,
and none in between. The last clause includes both dividing times. -/
theorem negative_split (M : Masses) {Q : Bodies E} (hq : triangle Q) (b : E)
    {H : ℝ} (h : 0 < H) (hr : H*√(M.spread Q) ≤ Arc.ratio*kappa M) :
    let P := (Arc.reference M h).period
    (∃! z : ℝ × Bodies E, Collapse M Q b z.1 z.2 ∧ M.energyOf Q z.2 = -H ∧ z.1 < P/4) ∧
    (∃ u W, Collapse M Q b u W ∧ M.energyOf Q W = -H ∧ 3*P/4 < u) ∧
    (∀ t V, Collapse M Q b t V → M.energyOf Q V = -H → t < P/4 ∨ 3*P/4 < t) := by
  let C := Arc.reference M h
  have hc : C.k = kappa M := Arc.ref_k M h
  have he : C.e = -H := Arc.ref_energy M h
  have hi := (Arc.cutoff_scale M h).mpr hr
  have ht := C.cutoff_time
  obtain ⟨s,u,V,W,hs,hu,_,_,hv,hw,hv',hw'⟩ :=
    Placement.separated M ⟨Q,hq⟩ b hc Arc.cutoff_mem hi
  have hm (t : ℝ) (U : Bodies E) (hu : Collapse M Q b t U) (hU : M.energyOf Q U = -H) :
      t ≤ C.elapsed Arc.cutoff ∨ C.period-C.elapsed Arc.cutoff ≤ t := by
    have hI := pow_le_pow_left₀ (sqrt_nonneg _) hi 2
    rw [sq_sqrt (Placement.size_pos M ⟨Q,hq⟩).le] at hI
    exact hu.excluded_interval hc (hU.trans he.symm).ge Arc.cutoff_mem hI
  change C.period-C.elapsed Arc.cutoff ≤ u at hu
  refine ⟨⟨(s,V),⟨hv,hv'.trans he,hs.trans_lt ht⟩,?_⟩,
    ⟨u,W,hw,hw'.trans he,by linarith only [ht,hu]⟩,?_⟩
  · rintro ⟨t,U⟩ ⟨hU,eU,ht'⟩
    change t < C.period/4 at ht'
    have hl := (hm t U hU eU).resolve_right (by linarith only [ht',ht,C.period_pos])
    have hh : t = s := hv.only_early hU hc hv' (eU.trans he.symm) hs hl
    subst t
    exact Prod.ext rfl ((physical_time M hq b hv.due).unique hU hv)
  intro t U hU eU
  rcases hm t U hU eU with h₁|h₂
  · exact Or.inl (h₁.trans_lt ht)
  exact Or.inr (by linarith only [h₂,ht])

end ThreeBody
