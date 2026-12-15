module

public import ThreeBody.SpaceFlyoutSizeCheck

/-! # Recognition from diameter measurements at fixed absolute resolution -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

lemma growth_of_lower {n : ℝ} (hn : 0 < n) (hl : 0 < L) (hc : 0 < c)
    (ha : Detection.height (a-2*L) < t) (hb : c*t ≤ b)
    (hu : 0 ≤ U) (hu' : U ≤ 2*t) (hr : 6*L ≤ c*t)
    (hk : (2*(2*pace n+1)/c)^2+3*L ≤ c*t) : Growth n L a b U := by
  let K := 2*(2*pace n+1)/c
  have hm := pace_nonneg n
  have hK : 0 < K := by unfold K;positivity
  have h₁ : c*t/2 ≤ b-3*L := by linarith only [hb,hr]
  have h₂ : 0 < b-3*L := by linarith only [hb,hr,hl]
  have h₃ : K ≤ √(b-3*L) := Real.le_sqrt_of_sq_le (by unfold K;linarith only [hb,hk])
  have h₄ := mul_le_mul h₁ h₃ hK.le h₂.le
  rw [show c*t/2*K = (2*pace n+1)*t by unfold K;field_simp] at h₄
  rw [growth_iff hn.le hu,show (b-3*L)^3 = ((b-3*L)*√(b-3*L))^2 by
    rw [mul_pow,Real.sq_sqrt h₂.le];ring]
  apply (sq_lt_sq₀ (add_nonneg (Detection.height_nonneg _) (mul_nonneg hm hu))
    (mul_nonneg h₂.le (Real.sqrt_nonneg _))).mpr
  linarith only [ha,h₄,mul_le_mul_of_nonneg_left hu' hm]

variable {n l a : ℚ} {b U : ℕ → ℚ} {δ : ℝ}

/-- The measurements may lose a fixed amount of absolute accuracy.
No demand for increasing precision, continuity in the data, or even
a bound on the number of intervening collisions. -/
lemma Linear.rounded (i : Linear D f) (hn : 0 < n) (hl : 0 < l) (ha : 0 < a)
    (hb : ∀ k : ℕ, (k:ℝ) ∈ D → diameter (f k) - δ ≤ (b k:ℝ))
    (hu : ∀ k : ℕ, (k:ℝ) ≤ (U k:ℝ) ∧ (U k:ℝ) ≤ (k:ℝ) + δ) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ) ∈ D ∧ compareSizes n l a (b k) (U k) = true := by
  obtain ⟨T,c,hc,hf,hg⟩ := i
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hp := div_pos hc two_pos
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun k : ℕ => c/2*(k:ℝ)) atTop atTop := ht.const_mul_atTop hp
  filter_upwards [ht.eventually (eventually_ge_atTop T),ht.eventually (eventually_ge_atTop δ),
    ht.eventually (eventually_gt_atTop (Detection.height ((a:ℝ)-2*(l:ℝ)))),
    hm.eventually (eventually_ge_atTop δ),hm.eventually (eventually_ge_atTop (6*(l:ℝ))),
    hm.eventually (eventually_ge_atTop ((2*(2*pace n+1)/(c/2))^2+3*(l:ℝ)))]
    with k hk hd ht' he hr hw
  have hq : 0 < (k:ℝ) := (Detection.height_nonneg _).trans_lt ht'
  have hs := hf hk
  have hx : c/2*(k:ℝ) ≤ b k := by linarith only [he,hg k hk,hb k hs]
  have hy := hq.trans_le (hu k).1
  have hz := (mul_pos hp hq).trans_le hx
  refine ⟨hs,(compare_iff ..).mpr ⟨hn,hl,ha,by exact_mod_cast hz,by exact_mod_cast hy,?_⟩⟩
  exact growth_of_lower hn' hl' hp ht' hx hy.le (by linarith only [(hu k).2,hd]) hr hw

/-- With conservative physical bounds the same fixed rational
comparison eventually recognizes every linear ejection from positions.
At a finite end the observations are simply unavailable. -/
theorem rounded_iff (A : MaximalFlight M Q V D f)
    (hn : M.G*M.total ≤ (n:ℝ)) (hl : 0 < l) (he : weight M ≤ -M.energyOf Q V * (l:ℝ))
    (ha : 0 < a) (hx : diameter Q ≤ (a:ℝ))
    (hb : ∀ k : ℕ, (k:ℝ) ∈ D →
      diameter (f k)-δ ≤ (b k:ℝ) ∧ (b k:ℝ) ≤ diameter (f k))
    (hu : ∀ k : ℕ, (k:ℝ) ≤ (U k:ℝ) ∧ (U k:ℝ) ≤ (k:ℝ) + δ) :
    AnyExit D f ↔ ∀ᶠ k : ℕ in atTop,
      (k:ℝ) ∈ D ∧ compareSizes n l a (b k) (U k) = true := by
  have hn' : 0 < n := by exact_mod_cast (Detection.positive_gravity M).trans_le hn
  refine ⟨fun i => i.linear.rounded hn' hl ha (fun k hk => (hb k hk).1) hu,?_⟩
  intro h
  obtain ⟨k,hk,ht,hi⟩ := ((eventually_gt_atTop (0:ℕ)).and h).exists
  exact compare_sound hi A hn he A.flight.origin ht (by exact_mod_cast hk)
    (by rw [A.position];exact hx) (hb k ht).2 (by rw [sub_zero];exact (hu k).1)

end Ejection
end Tidal

end ThreeBody.Space
