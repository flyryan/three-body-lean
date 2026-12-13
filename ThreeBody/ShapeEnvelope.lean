module

public import ThreeBody.ShapeForce

/-! # How a lower bound on the score controls the three pairs of sides -/
@[expose] public section
noncomputable section
open Real
namespace ThreeBody.Round

/-- Upper bound on the fraction of total squared length in any two sides. -/
def cap (a : ℝ) := (2+√(1-a))/3

lemma cap_pos (a : ℝ) : 0 < cap a := by unfold cap; positivity

lemma cap_le {a : ℝ} (ha : 0 ≤ a) : cap a ≤ 1 := by
  have h := sqrt_le_sqrt (sub_le_self 1 ha)
  rw [sqrt_one] at h
  unfold cap
  linarith only [h]

theorem pair_cap {a x y z : ℝ} (hs : 0 < x^2+y^2+z^2)
    (h : a ≤ 1-2*defect x y z/(x^2+y^2+z^2)^2) :
    x^2+y^2 ≤ cap a*(x^2+y^2+z^2) := by
  let S := x^2+y^2+z^2
  have hd : 2*defect x y z ≤ (1-a)*S^2 :=
    (div_le_iff₀ (sq_pos_of_pos hs)).mp (le_sub_comm.mp h)
  have ha : 0 ≤ 1-a := by
    have hh : 0 ≤ defect x y z := by unfold defect; positivity
    exact sub_nonneg.mpr (h.trans (sub_le_self _ (by positivity)))
  have he : (x^2+y^2-2*z^2)^2 ≤ (√(1-a)*S)^2 := by
    rw [mul_pow,sq_sqrt ha]
    unfold defect at hd
    linarith only [hd,sq_nonneg (x^2-y^2)]
  have hh := le_of_sq_le_sq he (mul_nonneg (sqrt_nonneg _) hs.le)
  unfold S at hh
  unfold cap
  linarith only [hh]

theorem all_caps {a x y z : ℝ} (hs : 0 < x^2+y^2+z^2)
    (h : a ≤ 1-2*defect x y z/(x^2+y^2+z^2)^2) :
    let s := cap a*(x^2+y^2+z^2)
    x^2+y^2 ≤ s ∧ y^2+z^2 ≤ s ∧ z^2+x^2 ≤ s := by
  have rotate (x y z : ℝ) : defect x y z = defect y z x := by unfold defect; ring
  have hr (x y z : ℝ) : x^2+y^2+z^2 = y^2+z^2+x^2 := by ring
  refine ⟨pair_cap hs h,?_⟩
  rw [hr x y z] at hs h ⊢
  rw [rotate x y z] at h
  refine ⟨pair_cap hs h,?_⟩
  rw [hr y z x] at hs h ⊢
  rw [rotate y z x] at h
  exact pair_cap hs h

/-- Pairwise information retained from the initial shape sharpens the force. -/
def multiplier (a : ℝ) := 1/(2*cap a^2)

lemma multiplier_zero : multiplier 0 = 1/2 := by norm_num [multiplier,cap]

lemma multiplier_pos (a : ℝ) : 0 < multiplier a := by
  have := cap_pos a
  unfold multiplier
  positivity

lemma multiplier_lower {a : ℝ} (ha : 0 ≤ a) : 1/2 ≤ multiplier a := by
  apply one_div_le_one_div_of_le (by have := cap_pos a;positivity)
  have hh := pow_le_pow_left₀ (cap_pos a).le (cap_le ha) 2
  linarith only [hh]

theorem force_at {x y z p q r m l a : ℝ} (hp : m ≤ p) (hq : m ≤ q) (hr : m ≤ r)
    (hm : 0 < m) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : a ≤ l) (hl : l = 1-2*defect x y z/(x^2+y^2+z^2)^2) :
    m*multiplier a*(1-l)*(p/x+q/y+r/z) ≤
      (p*x^2+q*y^2+r*z^2)*(p/x^3+q/y^3+r/z^3)-(p+q+r)*(p/x+q/y+r/z) := by
  have h : (p*x^2+q*y^2+r*z^2)*(p/x^3+q/y^3+r/z^3)-(p+q+r)*(p/x+q/y+r/z) =
      p*q*pair x y+q*r*pair y z+r*p*pair z x := by
    unfold pair
    field_simp
    ring
  have hs : 0 < x^2+y^2+z^2 := by positivity
  obtain ⟨h₁,h₂,h₃⟩ := all_caps hs (ha.trans_eq hl)
  have he := combine_at hp hq hr hm hx hy hz h₁ h₂ h₃
  have hc := cap_pos a
  rw [h,hl,sub_sub_cancel]
  apply le_of_mul_le_mul_left _ (show 0 < (cap a*(x^2+y^2+z^2))^2 by positivity)
  convert! he using 1
  unfold multiplier
  field_simp

end ThreeBody.Round
