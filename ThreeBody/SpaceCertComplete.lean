module

public import ThreeBody.SpaceCertSound
public import ThreeBody.SpaceCertNarrow

/-! # Eventual certification at every physical time in the clock range -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {u t s q T ε : ℝ}
  {l r : ℚ} {N : ℕ}

lemma timeResidual_continuous (T : ℝ) : Continuous (timeResidual T) := by
  unfold timeResidual
  fun_prop

lemma DiskData.clock_tests (D : DiskData v a) (hl : (l:ℝ) < u) (hr : u < (r:ℝ))
    (hq : edgeBound l r < 1) (hu : |u| < 1) (ht : stamp (v u) = T) :
    ∀ᶠ N in atTop,
      timeResidual T (partialState a l N) + (1+|T|) * seriesRemainder (edgeBound l r) N < 0 ∧
      (1+|T|) * seriesRemainder (edgeBound l r) N < timeResidual T (partialState a r N) := by
  have bl := (edge_left l r).trans_lt hq
  have br := (edge_right l r).trans_lt hq
  have h₁ : timeResidual T (v l) < 0 :=
    (residual_neg (D.positive _ bl)).mpr
      ((D.clock (abs_lt.mp bl) (abs_lt.mp hu) hl).trans_eq ht)
  have h₂ : 0 < timeResidual T (v r) :=
    (residual_pos (D.positive _ br)).mpr
      (ht.symm.trans_lt (D.clock (abs_lt.mp hu) (abs_lt.mp br) hr))
  have he := (seriesRemainder_tendsto (edge_nonneg l r) hq).const_mul (1+|T|)
  rw [mul_zero] at he
  have hleft := ((timeResidual_continuous T).continuousAt.tendsto.comp (D.tendsto bl)).add he
  rw [add_zero] at hleft
  have hright := (timeResidual_continuous T).continuousAt.tendsto.comp (D.tendsto br)
  obtain ⟨b,hb,hb'⟩ := exists_between h₂
  filter_upwards [hleft.eventually (gt_mem_nhds h₁),he.eventually (gt_mem_nhds hb),
    hright.eventually (lt_mem_nhds hb')] with N a b c using ⟨a,lt_trans b c⟩

def requiredRadius (h ε : ℝ) := min 1 (min (h/4) (ε * (h/2)^3 / 32))

lemma requiredRadius_pos {h : ℝ} (hh : 0 < h) (hε : 0 < ε) : 0 < requiredRadius h ε := by
  unfold requiredRadius
  positivity

lemma radius_suffices {h b d : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (hd : d < requiredRadius h ε) (hb : |h-b| ≤ d) :
    d < 1 ∧ 2*d < b ∧ 32*d < ε*b^3 := by
  obtain ⟨hd₁,hd'⟩ := lt_min_iff.mp hd
  obtain ⟨hd₂,hd₃⟩ := lt_min_iff.mp hd'
  have hhalf : h/2 ≤ b := by linarith [(abs_le.mp hb).2]
  refine ⟨hd₁,by linarith,?_⟩
  exact lt_of_lt_of_le (by linarith only [hd₃] : 32*d < ε*(h/2)^3)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf 3) hε.le)

/-- No lower bound for the clock derivative appears. Strict ordering of
the clock gives strict inequalities on the two sides, even when its
derivative at the target vanishes. -/
theorem DiskData.eventually_certified (D : DiskData v a) (hu : |u| < 1)
    (ht : stamp (v u) = T) (hε : 0 < ε) :
    ∃ l r : ℚ, (l:ℝ) < u ∧ u < (r:ℝ) ∧ ∀ᶠ N in atTop, Certificate a T ε l r N := by
  have hh := D.positive _ hu
  obtain ⟨l,r,hl,hr,hq,hvar⟩ := narrow_bracket hu (requiredRadius_pos hh hε)
  refine ⟨l,r,hl,hr,?_⟩
  have ho : l < r := by exact_mod_cast hl.trans hr
  filter_upwards [D.clock_tests hl hr hq hu ht,
    (stateRadius_tendsto hq).eventually (gt_mem_nhds hvar)] with N hclock hsize
  have hmid := (sphere_height_sub _ _).trans (D.interval_error hl hr hq N)
  obtain ⟨hs,hb,hp⟩ := radius_suffices hε hh hsize hmid
  exact ⟨ho,hq,hclock.1,hclock.2,hs,hb,hp⟩

theorem DiskData.complete (D : DiskData v a) (hu : |u| < 1)
    (ht : stamp (v u) = T) (hε : 0 < ε) :
    ∃ l r : ℚ, ∃ N : ℕ, Certificate a T ε l r N := by
  obtain ⟨l,r,_,_,he⟩ := D.eventually_certified hu ht hε
  exact ⟨l,r,he.exists⟩

end ThreeBody.Space
