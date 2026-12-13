module

public import ThreeBody.SpaceMeterInverse

/-! # Accumulated physical clock gain over an arbitrary number of contacts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Meter
variable {M : Masses} {e b s t x y a P L : ℝ} {z : ℝ → Phase} {p : Phase} {v w : Sphere}

/-- Sum short-step lower bounds without any hypothesis on the number of
binary contacts in the interval. -/
lemma aggregate (H : Run M e z) (hb : 0 < b)
    (hs : ∀ x ∈ Icc s (s+t), b ≤ barrier (globe M e z x))
    {d : ℝ} (hd : 0 < d) (hr : d ≤ radius M e b)
    {m : ℕ} (hm : (m:ℝ)*d ≤ t) :
    (m:ℝ) * (gain M b * d^3) ≤
      stamp (globe M e z (s+(m:ℝ)*d)) - stamp (globe M e z s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ] at hm ⊢
    have hm' : (m:ℝ)*d ≤ t := by linarith only [hd,hm]
    have hx : s+(m:ℝ)*d ∈ Icc s (s+t) :=
      ⟨le_add_of_nonneg_right (by positivity),add_le_add_right hm' s⟩
    have hu := hs _ hx
    have hb₁ := hu.trans ((barrier_le_height _ _).trans (height_le _ _))
    have h := cubic H hb hb₁ hu hd hr
    rw [show s+((m:ℝ)+1)*d = s+(m:ℝ)*d+d by ring]
    linarith only [ih hm',h]

/-- Once the interval is at least one full short step, the lower bound is
linear in elapsed sphere time. -/
theorem linear (H : Run M e z) (hb : 0 < b)
    (hs : ∀ x ∈ Icc s (s+t), b ≤ barrier (globe M e z x))
    (hr : radius M e b ≤ t) :
    gain M b / 2 * radius M e b ^ 2 * t ≤
      stamp (globe M e z (s+t)) - stamp (globe M e z s) := by
  let r := radius M e b
  have h : 0 < r := radius_pos M e hb
  have hg := gain_pos M hb
  let m := ⌊t/r⌋₊
  have h₀ : 1 ≤ t/r := (le_div_iff₀ h).mpr (by simpa using hr)
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (Nat.le_floor (by simpa using h₀) : 1 ≤ m)
  have hm : (m:ℝ)*r ≤ t :=
    (le_div_iff₀ h).mp (Nat.floor_le (zero_le_one.trans h₀))
  have ht : t < ((m:ℝ)+1)*r := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)
  have h₂ : t ≤ 2*(m:ℝ)*r := by linarith only [ht,mul_le_mul_of_nonneg_right h₁ h.le]
  calc
    _ ≤ gain M b / 2 * r^2 * (2*(m:ℝ)*r) :=
      mul_le_mul_of_nonneg_left h₂ (by change 0 ≤ gain M b / 2 * r^2; positivity)
    _ = (m:ℝ) * (gain M b * r^3) := by ring
    _ ≤ _ := (aggregate H hb hs h le_rfl hm).trans
      (sub_le_sub (H.globe_strict.monotone (add_le_add_right hm s)) le_rfl)

/-- A single lower bound valid also for a short last step. -/
theorem uniform_gain (H : Run M e z) (hb : 0 < b)
    (hs : ∀ x ∈ Icc s (s+t), b ≤ barrier (globe M e z x)) (ht : 0 ≤ t) :
    gain M b / 2 * (min t (radius M e b))^2 * t ≤
      stamp (globe M e z (s+t)) - stamp (globe M e z s) := by
  rcases le_total (radius M e b) t with hr|hr
  · rw [min_eq_right hr]
    exact linear H hb hs hr
  rw [min_eq_left hr]
  rcases ht.eq_or_lt with ht|ht
  · simp [← ht]
  have hm := hs s ⟨le_rfl,le_add_of_nonneg_right ht.le⟩
  have h₁ := hm.trans ((barrier_le_height _ _).trans (height_le _ _))
  have hg := gain_pos M hb
  exact le_trans (by linarith only [show 0 ≤ gain M b * t^3 by positivity])
    (cubic H hb h₁ hm ht hr)

/-- An upper budget on normalized elapsed time from physical elapsed time. -/
theorem span_le (H : Run M e z) (hb : 0 < b) {T : ℝ}
    (hs : ∀ x ∈ Icc s (s+t), b ≤ barrier (globe M e z x))
    (hT : stamp (globe M e z (s+t)) - stamp (globe M e z s) ≤ T) :
    t ≤ max (radius M e b) (2*T/(gain M b * radius M e b ^ 2)) := by
  rcases le_total t (radius M e b) with hr|hr
  · exact le_max_of_le_left hr
  have hg := gain_pos M hb
  have hp := radius_pos M e hb
  refine le_max_of_le_right ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith only [linear H hb hs hr,hT]

end Meter

end ThreeBody.Space
