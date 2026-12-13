module

public import ThreeBody.SpaceSearchErrors

/-! # No false positives from the rational clock and position checks -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}

variable {u : ℝ}

lemma straddle (ok : check o ε b = true) (H : AccurateAt o a T b) (D : DiskData v a) :
    stamp (v b.l) < T ∧ T < stamp (v b.r) := by
  obtain ⟨_,hq,hl,hr,_⟩ := (check_real _ _ _).mp ok
  rw [← residual_neg (D.positive _ ((edge_left _ _).trans_lt hq)),
    ← residual_pos (D.positive _ ((edge_right _ _).trans_lt hq))]
  exact ⟨by linarith only [hl,(abs_le.mp (H.clock D hq (edge_left _ _))).2],
    by linarith only [hr,(abs_le.mp (H.clock D hq (edge_right _ _))).1]⟩

theorem attains (ok : check o ε b = true) (H : AccurateAt o a T b) (D : DiskData v a) :
    ∃ u : ℝ, |u| < 1 ∧ stamp (v u) = T := by
  obtain ⟨ho,hq,_⟩ := (check_real _ _ _).mp ok
  exact D.straddle_attains ho hq (straddle ok H D).1 (straddle ok H D).2

theorem bracket (ok : check o ε b = true) (H : AccurateAt o a T b) (D : DiskData v a)
    (hu : |u| < 1) (ht : stamp (v u) = T) :
    (b.l:ℝ) < u ∧ u < (b.r:ℝ) := by
  have hs := straddle ok H D
  rw [← ht] at hs
  have hq := ((check_real _ _ _).mp ok).2.1
  have hm := D.clock.monotoneOn
  have hu' : u ∈ Ioo (-1:ℝ) 1 := abs_lt.mp hu
  refine ⟨lt_of_not_ge ?_,lt_of_not_ge ?_⟩
  · exact fun h => hs.1.not_ge (hm hu' (abs_lt.mp ((edge_left _ _).trans_lt hq)) h)
  · exact fun h => hs.2.not_ge (hm (abs_lt.mp ((edge_right _ _).trans_lt hq)) hu' h)

theorem state_bound (ok : check o ε b = true) (H : AccurateAt o a T b) (D : DiskData v a)
    (hu : |u| < 1) (ht : stamp (v u) = T) :
    ‖v u - lift (midVector o b)‖ ≤ (b.radius:ℝ) := by
  obtain ⟨hl,hr⟩ := bracket ok H D hu ht
  exact H.midpoint D ((check_real _ _ _).mp ok).2.1 hl hr

lemma high_pos (ok : check o ε b = true) (H : AccurateAt o a T b) (D : DiskData v a) :
    0 < (high o b:ℝ) := by
  obtain ⟨u,hu,ht⟩ := attains ok H D
  have h := (norm_nonneg _).trans (state_bound ok H D hu ht)
  obtain ⟨_,_,_,_,_,hh,_⟩ := (check_real _ _ _).mp ok
  linarith

theorem sound_with_margin (ok : check o ε b = true) (H : AccurateAt o a T b)
    (D : DiskData v a) (M : Masses) (hu : |u| < 1) (ht : stamp (v u) = T) :
    ‖projected M (v u) - projected M (lift (midVector o b))‖ +
      8*(noise b.k:ℝ)/(high o b:ℝ)^2 < (ε:ℝ) := by
  obtain ⟨_,_,_,_,hs,hh,hp⟩ := (check_real _ _ _).mp ok
  have h := high_pos ok H D
  have he := projected_error M (D.bounded _ hu) (state_bound ok H D hu ht) hs
    (hh.trans_eq (cast_high o b))
  rw [← cast_high] at he
  refine lt_of_le_of_lt (add_le_add he le_rfl) ?_
  have hz := (div_lt_iff₀ (pow_pos h 3)).mpr hp
  exact lt_of_eq_of_lt (by field_simp) hz

theorem sound (ok : check o ε b = true) (H : AccurateAt o a T b)
    (D : DiskData v a) (M : Masses) (hu : |u| < 1) (ht : stamp (v u) = T) :
    ‖projected M (v u) - projected M (lift (midVector o b))‖ < (ε:ℝ) := by
  have h := noise_pos b.k
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 8*(noise b.k:ℝ)/(high o b:ℝ)^2)).trans_lt
    (sound_with_margin ok H D M hu ht)

end Search

end ThreeBody.Space
