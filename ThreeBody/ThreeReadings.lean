module

public import ThreeBody.LogRadius
public import ThreeBody.TangentBounds

/-! # The three pole-chart samples in draft CF

The program checks bounds on height differences and log-radius readings.
The times, peak and critical energy need not be known numerically.
-/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Lobe

/-- Exact rational proposed by the numerical search, not a presumed root. -/
def probe : ℝ :=
  5126394983418244385962783945791578320491531457584599612966368995374155953659758522 / 10^83

/-- These comparisons are made before rounding for display. The correspondence
of the numerical samples to the profile and its clock is an analytic input. -/
structure Shots (S : ℝ → ℝ → ℝ) (k y : ℝ) : Prop where
  data : ∃ (x : ℝ → ℝ) (a b c : ℝ),
    LogRadius x k ∧ a ∈ window ∧ b ∈ window ∧ c ∈ window ∧
    0 < x a - x b ∧ x a - x b ≤ 164 / 10^39 ∧
    0 < x b - x c ∧ x b - x c ≤ 164 / 10^39 ∧
    129 / 10^77 ≤ S k b - S k a ∧ 129 / 10^77 ≤ S k b - S k c ∧
    |S k b - y| ≤ 1 / 10^82

private theorem limit_slope {p d : ℝ} (h : 0 < d) (hd : d ≤ 110 / 10^39)
    (drop : 129 / 10^77 ≤ 3 / 8 * d^2 - p*d) : p ≤ 3 / 10^38 := by
  by_contra! bad
  have h₁ := mul_lt_mul_of_pos_right bad h
  have h₂ := mul_le_mul_of_nonneg_left hd h.le
  linarith only [h₁,h₂,hd,drop]

namespace Shots
variable {S : ℝ → ℝ → ℝ} {floor k y : ℝ} (P : Shots S k y)
include P

/-- The height deficits at both outer samples and the *separate* bounds
on their times constrain the sign-unknown derivative at the middle sample. -/
theorem slope (H : Bounds S floor) (hk : k ∈ band) :
    ∃ b ∈ window, |S k b - y| ≤ 1 / 10^82 ∧ |deriv (S k) b| ≤ 3 / 10^38 := by
  obtain ⟨x,a,b,c,X,ha,hb,hc,p,q,r,s,da,dc,e⟩ := P.data
  obtain ⟨u,v⟩ := X.step ha hb p q
  obtain ⟨w,z⟩ := X.step hb hc r s
  have low := (H.parabola hk hb ha).1
  have high := (H.parabola hk hb hc).1
  refine ⟨b,hb,e,abs_le.mpr ⟨?_,?_⟩⟩
  · have est : -deriv (S k) b ≤ 3 / 10^38 := by
      apply limit_slope u v
      linarith only [low,da]
    linarith only [est]
  apply limit_slope w z
  linarith only [high,dc]

/-- An upper bound for the unsampled peak. This includes the interval
error in the middle reading itself. -/
theorem residual (H : Bounds S floor) (hk : k ∈ band) :
    -(1 / 10^82) ≤ H.top k - y ∧ H.top k - y < 8 / 10^76 := by
  obtain ⟨t,ht,e,d⟩ := P.slope H hk
  have lower : S k t ≤ H.top k := (H.peak hk).maximum ht
  obtain ⟨lo,hi⟩ := abs_le.mp e
  obtain ⟨a,b⟩ := abs_le.mp d
  have square := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)
  have bound := H.height_from_slope hk ht
  constructor
  · linarith only [lo,lower]
  linarith only [hi,square,bound]

end Shots
end ThreeBody.Lobe
