module

public import ThreeBody.SpaceFlyoutTwoReadings

/-! # A rational test on outward-rounded diameter data -/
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

/-- All arguments are scalars. n is an upper bound on G times total
mass and L is an upper bound for the short-side scale. The first
diameter and elapsed time are rounded up and the second diameter down.
No square root or division by a measured quantity occurs. -/
def Growth (n L a b U : ℝ) : Prop :=
  let x := (max 0 (a-2*L))^3
  let y := 9/2*n*U^2
  let z := (b-3*L)^3
  0 < z-x-y ∧ 4*x*y < (z-x-y)^2

lemma height_sq (x : ℝ) : Detection.height x ^ 2 = (max 0 x)^3 := by
  rcases le_total x 0 with h|h
  · rw [Detection.height_zero h,max_eq_left h]; norm_num
  rw [max_eq_right h,Detection.height,mul_pow,Real.sq_sqrt h]
  ring

lemma split_radicals (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^2 < c ↔ 0 < c-a^2-b^2 ∧ 4*a^2*b^2 < (c-a^2-b^2)^2 := by
  have hq : 0 ≤ 2*a*b := by positivity
  rw [show 4*a^2*b^2 = (2*a*b)^2 by ring]
  constructor
  · intro h
    have hv : 2*a*b < c-a^2-b^2 := by linarith only [h]
    exact ⟨hq.trans_lt hv,(sq_lt_sq₀ hq (hq.trans_lt hv).le).mpr hv⟩
  rintro ⟨hv,hw⟩
  have hm := (sq_lt_sq₀ hq hv.le).mp hw
  linarith only [hm]

def pace (n : ℝ) := 3/2*√(2*n)

lemma pace_mono : Monotone pace := by
  intro a b h
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h two_pos.le)) (by norm_num)

lemma pace_nonneg (n : ℝ) : 0 ≤ pace n := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

lemma growth_iff {n : ℝ} (hn : 0 ≤ n) (hu : 0 ≤ U) :
    Growth n L a b U ↔
      (Detection.height (a-2*L)+pace n*U)^2 < (b-3*L)^3 := by
  have hv : (pace n*U)^2 = 9/2*n*U^2 := by
    rw [pace,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg two_pos.le hn)]
    ring
  rw [split_radicals (Detection.height_nonneg _) (mul_nonneg (pace_nonneg _) hu),
    height_sq,hv]
  rfl

theorem Growth.escape {n : ℝ} (i : Growth n L a b U)
    (H : Journey M e D f) (h : Short M e L)
    (hn : Detection.gravity M ≤ n)
    (hs : s ∈ D) (ht : t ∈ D) (hst : s < t)
    (ha : diameter (f s) ≤ a) (hb : b ≤ diameter (f t)) (hu : t-s ≤ U) :
    AnyExit D f := by
  have hp := sub_nonneg.mpr hst.le
  have hv := (growth_iff ((Detection.positive_gravity M).le.trans hn) (hp.trans hu)).mp i
  have hw : Detection.slope M * (t-s) ≤ pace n * U :=
    mul_le_mul (pace_mono hn) hu hp (pace_nonneg _)
  have hh := add_le_add (height_mono (sub_le_sub ha (le_refl (2*L)))) hw
  have hc := pow_le_pow_left₀ (add_nonneg (Detection.height_nonneg _)
    (mul_nonneg (Detection.slope_pos M).le hp)) hh 2
  have hk : b-3*L ≤ diameter (f t)-3*L := sub_le_sub hb le_rfl
  apply (two_readings H h hs).mpr
  exact ⟨t,ht,hst,hc.trans_lt (hv.trans_le ((Odd.strictMono_pow (by decide : Odd 3)).monotone hk))⟩

/-- Exact readings of the two diameters are enough for a converse.
The mass and energy bounds may remain conservative. -/
lemma Linear.covers (i : Linear D f) {n : ℝ} (hn : 0 < n) (L s : ℝ) :
    ∀ᶠ t in atTop, t ∈ D ∧ s < t ∧ Growth n L (diameter (f s)) (diameter (f t)) (t-s) := by
  let M : Masses := ⟨1,1,1,n/3,one_pos,one_pos,one_pos,by positivity⟩
  have hm : Detection.slope M = pace n := by
    have hg : Detection.gravity M = n := by
      simp only [Detection.gravity,Masses.total,M];ring
    rw [Detection.slope,hg]
    rfl
  filter_upwards [i.eventual M L s] with t ht
  obtain ⟨hd,hst,hh⟩ := ht
  rw [Overshoot,hm] at hh
  exact ⟨hd,hst,(growth_iff hn.le (sub_nonneg.mpr hst.le)).mpr hh⟩

end Ejection
end Tidal

end ThreeBody.Space
