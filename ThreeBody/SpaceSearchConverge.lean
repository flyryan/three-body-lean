module

public import ThreeBody.SpaceSearchPath

/-! # The bounded scan eventually succeeds on every fixed bracket that contains the target -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}
variable {u : ℝ} {l r : ℚ}

def crosses (o : Oracle) (b : Box) : Bool :=
  decide (probe o b b.l + margin o b < 0 ∧ margin o b < probe o b b.r)

lemma crosses_real (o : Oracle) (b : Box) :
    crosses o b = true ↔ (residual o b b.l:ℝ) + (margin o b:ℝ) < 0 ∧
      (margin o b:ℝ) < (residual o b b.r:ℝ) := by
  simp only [crosses,decide_eq_true_eq,probe_eq]
  norm_cast

lemma Accurate.crosses_eventually (H : Accurate o a T) (D : DiskData v a)
    (hu : |u| < 1) (ht : stamp (v u) = T)
    (hl : (l:ℝ) < u) (hr : u < (r:ℝ)) (hq : edgeBound l r < 1) :
    ∀ᶠ n in atTop, crosses o (budgetBox l r n) = true := by
  have hl' := (edge_left l r).trans_lt hq
  have hr' := (edge_right l r).trans_lt hq
  have hneg := (residual_neg (D.positive _ hl')).mpr
    ((D.clock (abs_lt.mp hl') (abs_lt.mp hu) hl).trans_eq ht)
  have hpos := (residual_pos (D.positive _ hr')).mpr
    (ht.symm.trans_lt (D.clock (abs_lt.mp hu) (abs_lt.mp hr') hr))
  have hm := H.budget_margin hq
  have hb := (H.budget_residual D hq (edge_left _ _)).add hm
  rw [add_zero] at hb
  filter_upwards [hb.eventually_lt_const hneg,
    hm.eventually_lt (H.budget_residual D hq (edge_right _ _)) hpos] with n h₁ h₂
  exact (crosses_real _ _).mpr ⟨h₁,h₂⟩

lemma Accurate.eventual_finish (H : Accurate o a T) (D : DiskData v a)
    (hu : |u| < 1) (ht : stamp (v u) = T) (hε : 0 < ε)
    (hl : (l:ℝ) < u) (hr : u < (r:ℝ)) (hq : edgeBound l r < 1)
    (hw : (r:ℝ)-l < ε)
    (hsize : stateVariation l r < requiredRadius (v u).2.2 ε) :
    ∀ᶠ n in atTop, finish o ε (budgetBox l r n) = true := by
  have hh := H.budget_high D hq
  have he := budget_radius hq
  have hb : |(v u).2.2 - (v (midArg l r)).2.2| ≤ stateVariation l r := by
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hh).abs he ?_
    refine Eventually.of_forall fun n => ?_
    simp only [cast_high]
    exact (sphere_height_sub _ _).trans ((H.onBox _).midpoint D hq hl hr)
  obtain ⟨hs,h₁,h₂⟩ := radius_suffices (Rat.cast_pos.mpr hε) (D.positive _ hu) hsize hb
  have h₃ := (he.const_mul 32).add ((budget_noise.const_mul 8).mul hh)
  rw [mul_zero,zero_mul,add_zero] at h₃
  have h₄ := h₃.eventually_lt ((hh.pow 3).const_mul (ε:ℝ)) h₂
  have h₅ : r-l < ε := by exact_mod_cast hw
  filter_upwards [H.crosses_eventually D hu ht hl hr hq,
    he.eventually_lt_const hs,(he.const_mul 2).eventually_lt hh h₁,h₄]
    with n hc hsmall hheight hprecise
  obtain ⟨hbefore,hafter⟩ := (crosses_real _ _).mp hc
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true h₅,(check_real _ _ _).mpr ?_⟩
  exact ⟨by change l < r; exact_mod_cast hl.trans hr,hq,hbefore,hafter,hsmall,hheight,hprecise⟩

theorem Accurate.scan_eventually (H : Accurate o a T) (D : DiskData v a)
    (hu : |u| < 1) (ht : stamp (v u) = T) (hε : 0 < ε)
    (hl : (l:ℝ) < u) (hr : u < (r:ℝ)) (hq : edgeBound l r < 1) :
    ∀ᶠ n in atTop, check o ε (scan o ε (bits n) (budgetBox l r n)) = true := by
  have hp := Rat.cast_pos (K := ℝ) |>.mpr hε
  obtain ⟨d,hd⟩ := inside_after hl hr hq
    (lt_min hp (requiredRadius_pos (D.positive _ hu) hp))
  obtain ⟨L,R,hL,hR,he,hw,hpath⟩ := H.stable_walk D hu ht hl hr hq d
  obtain ⟨hw₁,hw₂⟩ := hd L R he hw
  have hfinish := H.eventual_finish D hu ht hε hL hR (he.trans_lt hq)
    (lt_min_iff.mp hw₁).1 (lt_min_iff.mp hw₂).2
  filter_upwards [hpath,hfinish,bits_limit.eventually (eventually_ge_atTop d)]
    with n hn hf hk
  exact scan_success hk (by rw [hn]; exact hf)

end Search

end ThreeBody.Space
