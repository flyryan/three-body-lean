module

public import ThreeBody.HeightWindow

/-! # Exact count of first-return candidates at every nonnegative energy -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Lobe

/-- Outside this rectangle candidate times have to be ruled out by
the dynamics. This definition counts only points in the rectangle. -/
def times (S : ℝ → ℝ → ℝ) (y r e : ℝ) :=
  {t | e*r ∈ band ∧ t ∈ window ∧ S (e*r) t = y}

def extra (e c : ℝ) : ℕ := if e < c then 2 else if e = c then 1 else 0

def total (e c : ℝ) : ℕ := if e < c then 3 else if e = c then 2 else 1

theorem add_direct (e c : ℝ) : extra e c + 1 = total e c := by
  unfold extra total
  split_ifs <;> decide

theorem total_two {e c : ℝ} : total e c = 2 ↔ e = c := by
  unfold total
  split_ifs with h g
  · simp [h.ne]
  · simp [g]
  simp [g]

variable {S : ℝ → ℝ → ℝ} {floor r y k e c : ℝ}

theorem times_eq (hk : e*r ∈ band) : times S y r e = level (S (e*r)) left right y := by
  ext t
  simp [times, level, window, hk]

theorem times_empty (hk : e*r ∉ band) : times S y r e = ∅ := by
  ext t
  simp [times, hk]

namespace Bounds
variable (H : Bounds S floor)
include H

/-- The energy in the maximum test is scaled by the fixed size of the
triangle. At the transition the only extra time is the turn itself. -/
theorem counts (hf : floor ≤ y) (hr : 0 < r)
    (hc : c*r ∈ band) (hit : H.top (c*r) = y) (he : 0 ≤ e) :
    (times S y r e).Finite ∧ (times S y r e).ncard = extra e c := by
  by_cases hk : e*r ∈ band
  · have q := H.peak hk
    have h := H.low _ hk
    rw [times_eq hk]
    obtain ⟨fin,eq⟩ := q.count (h.1.trans_le hf) (h.2.trans_le hf)
    change _ = if y < H.top (e*r) then 2 else if y = H.top (e*r) then 1 else 0 at eq
    have less : y < H.top (e*r) ↔ e < c := by
      rw [← hit, H.decreases.lt_iff_gt hc hk, mul_lt_mul_iff_left₀ hr]
    have same : y = H.top (e*r) ↔ e = c := by
      rw [← hit,H.decreases.injOn.eq_iff hc hk, mul_left_inj' hr.ne',eq_comm]
    exact ⟨fin,by simpa only [less,same,extra] using eq⟩
  have h : c < e := by
    by_contra! h
    exact hk ⟨mul_nonneg he hr.le,(mul_le_mul_of_nonneg_right h hr.le).trans hc.2⟩
  rw [times_empty hk,ncard_empty,extra,ite_eq_right h.not_gt,ite_eq_right h.ne']
  exact ⟨finite_empty,rfl⟩

theorem critical (small : H.top 0 - floor < 18/100000)
    (hf : floor ≤ y) (hy : y < H.top 0) (hr : 0 < r) :
    ∃! c, 0 < c ∧ c*r < cap ∧ H.top (c*r) = y := by
  obtain ⟨k,⟨hk,he⟩,uq⟩ := H.crossing small hf hy
  refine ⟨k/r, ⟨div_pos hk.1 hr,?_⟩, ?_⟩
  · rw [div_mul_cancel₀ _ hr.ne']
    exact ⟨hk.2,he⟩
  rintro z ⟨hz,hb,h'⟩
  exact (eq_div_iff hr.ne').mpr (uq (z*r) ⟨⟨mul_pos hz hr,hb⟩,h'⟩)

/-- Higher target and larger radius both lower the transition energy. -/
theorem earlier {r₁ r₂ c₁ c₂ : ℝ} (hr : 0 < r₁) (hr' : r₁ ≤ r₂)
    (hc : 0 ≤ c₂) (h₁ : c₁*r₁ ∈ band) (h₂ : c₂*r₂ ∈ band)
    (h : H.top (c₁*r₁) < H.top (c₂*r₂)) : c₂ < c₁ := by
  by_contra! hn
  exact h.not_ge (H.decreases.antitoneOn h₁ h₂
    ((mul_le_mul_of_nonneg_right hn hr.le).trans (mul_le_mul_of_nonneg_left hr' hc)))

end Bounds
end ThreeBody.Lobe
