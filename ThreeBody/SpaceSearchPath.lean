module

public import ThreeBody.SpaceSearchSign

/-! # Finite halving histories stabilize at sufficiently high precision -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}
variable {u : ℝ} {l r : ℚ}

lemma sub_inside (l r : ℚ) (s : Ordering) (h : l < r) :
    l ≤ subLeft l r s ∧ subLeft l r s ≤ subRight l r s ∧ subRight l r s ≤ r := by
  cases s <;> simp only [subLeft,subRight] <;>
    constructor <;> first | linarith | constructor <;> linarith

lemma edge_shrink (l r : ℚ) (s : Ordering) (h : l < r) :
    edgeBound (subLeft l r s) (subRight l r s) ≤ edgeBound l r := by
  obtain ⟨hl,h₀,hr⟩ := sub_inside l r s h
  have ge : (l:ℝ) ≤ subLeft l r s := by exact_mod_cast hl
  have le : (subRight l r s:ℝ) ≤ r := by exact_mod_cast hr
  have mm : (subLeft l r s:ℝ) ≤ subRight l r s := by exact_mod_cast h₀
  have h₁ := (abs_le.mp (edge_left l r)).1.trans ge
  have h₂ := le.trans (abs_le.mp (edge_right l r)).2
  exact max_le (abs_le.mpr ⟨h₁,mm.trans h₂⟩) (abs_le.mpr ⟨h₁.trans mm,h₂⟩)

/-- For each fixed depth the same enclosing dyadic interval eventually
appears. No lower speed of the physical clock is required. -/
theorem Accurate.stable_walk (H : Accurate o a T) (D : DiskData v a)
    (hu : |u| < 1) (ht : stamp (v u) = T)
    (hl : (l:ℝ) < u) (hr : u < (r:ℝ)) (hq : edgeBound l r < 1) (d : ℕ) :
    ∃ L R : ℚ, (L:ℝ) < u ∧ u < (R:ℝ) ∧ edgeBound L R ≤ edgeBound l r ∧
      R-L = (r-l)*(1/2:ℚ)^d ∧
      ∀ᶠ n in atTop, walk o (budgetBox l r n) d = budgetBox L R n := by
  induction d with
  | zero =>
    exact ⟨l,r,hl,hr,le_rfl,by ring,Eventually.of_forall fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨L,R,hL,hR,he,hw,hb⟩ := ih
    obtain ⟨s,h₁,h₂,h₃⟩ := H.decision D hu ht hL hR (he.trans_lt hq)
    refine ⟨subLeft L R s,subRight L R s,h₁,h₂,?_,?_,?_⟩
    · exact (edge_shrink L R s (by exact_mod_cast hL.trans hR)).trans he
    · rw [half_width,hw,pow_succ]
      ring
    · filter_upwards [hb,h₃] with n hn hs
      simp only [walk,hn,nextBox,hs]
      rfl

lemma inside_after (hl : (l:ℝ) < u) (hr : u < (r:ℝ)) (hq : edgeBound l r < 1)
    {c : ℝ} (hc : 0 < c) :
    ∃ d : ℕ, ∀ L R : ℚ, edgeBound L R ≤ edgeBound l r →
      R-L = (r-l)*(1/2:ℚ)^d → (R:ℝ)-L < c ∧ stateVariation L R < c := by
  have hw := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hm := hw.const_mul ((r:ℝ)-l)
  rw [mul_zero] at hm
  have hd := (hm.const_mul 3).div_const ((1 - edgeBound l r)^2)
  rw [mul_zero,zero_div] at hd
  obtain ⟨d,hd₁,hd₂⟩ := ((hm.eventually_lt_const hc).and (hd.eventually_lt_const hc)).exists
  refine ⟨d,fun L R he h => ?_⟩
  have h' : (R:ℝ)-L = ((r:ℝ)-l)*(1/2:ℝ)^d := by
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,
      Rat.cast_ofNat] using congrArg (fun x : ℚ => (x:ℝ)) h
  rw [stateVariation,h']
  have hh : 0 < (r:ℝ)-l := sub_pos.mpr (hl.trans hr)
  have hp := sub_pos.mpr hq
  exact ⟨hd₁,lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ hp.le (sub_le_sub_left he 1) 2)) hd₂⟩

end Search

end ThreeBody.Space
