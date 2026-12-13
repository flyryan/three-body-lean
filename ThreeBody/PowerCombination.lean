module

public import ThreeBody.PowerExpansion
public import ThreeBody.PowerAccuracy

/-! # The torque as a linear combination of three gap moments -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

def fourth : Kernel 4 := third.step

lemma fourth_mass : fourth.mass = 63*π/512 := by
  unfold fourth
  simp only [Kernel.step,third_mass]
  norm_num
  ring

/-- Coefficients of g times the gap squared, acting linearly on moments. -/
def mixed (lam b e X Y Z : ℝ) :=
  3*lam*X + lam*(9*b*X + (6-12*b)*Y)*e +
    lam*(18*b^2*X + (24*b-48*b^2)*Y + (10-30*b+30*b^2)*Z)*e^2

lemma mixed_gap (lam b e a : ℝ) :
    mixed lam b e 1 a (a^2) * a^2 = mixed lam b e (a^2) (a^3) (a^4) := by
  unfold mixed
  ring

lemma mixed_deriv (lam b e : ℝ) {X Y Z : ℝ → ℝ} {x y z t : ℝ}
    (hx : HasDerivAt X x t) (hy : HasDerivAt Y y t) (hz : HasDerivAt Z z t) :
    HasDerivAt (fun τ => mixed lam b e (X τ) (Y τ) (Z τ))
      (mixed lam b e x y z) t :=
  ((hx.const_mul (3*lam)).add
    ((((hx.const_mul (9*b)).add (hy.const_mul (6-12*b))).const_mul lam).mul_const e)).add
    (((((hx.const_mul (18*b^2)).add (hy.const_mul (24*b-48*b^2))).add
      (hz.const_mul (10-30*b+30*b^2))).const_mul lam).mul_const (e^2))

lemma mixed_cont (lam b e : ℝ) {X Y Z : ℝ → ℝ} {S : Set ℝ}
    (hx : ContinuousOn X S) (hy : ContinuousOn Y S) (hz : ContinuousOn Z S) :
    ContinuousOn (fun τ => mixed lam b e (X τ) (Y τ) (Z τ)) S := by
  unfold mixed
  fun_prop

lemma mixed_match {ι : Type*} {L : Filter ι} {e X Y Z U V W : ι → ℝ}
    (lam b : ℝ) (he : Tendsto e L (𝓝 0)) (hx : Matches L e X U)
    (hy : Matches L e Y V) (hz : Matches L e Z W) :
    Matches L e (fun i => mixed lam b (e i) (X i) (Y i) (Z i))
      (fun i => mixed lam b (e i) (U i) (V i) (W i)) :=
  ((hx.const_mul (3*lam)).add
    ((((hx.const_mul (9*b)).add (hy.const_mul (6-12*b))).const_mul lam).mul_right he)).add
    (((((hx.const_mul (18*b^2)).add (hy.const_mul (24*b-48*b^2))).add
      (hz.const_mul (10-30*b+30*b^2))).const_mul lam).mul_right (he.pow 2))

def W₀ (s lam : ℝ) := 3 * lam * √(2/s) * (5*π/32)
def W₁ (b : ℝ) := 7/4 - b/2
def W₂ (b : ℝ) := (21 - 7*b - b^2)/8
def factor (b e : ℝ) := 1 + W₁ b * e + W₂ b * e^2

lemma torque_mass {s : ℝ} (hs : 0 < s) (lam b e : ℝ) :
    mixed lam b e (second.value s) (third.value s) (fourth.value s) =
      W₀ s lam * factor b e := by
  unfold mixed Kernel.value W₀ factor W₁ W₂
  rw [third_mass,fourth_mass,show second.mass = 5*π/32 by rfl,← torque_value hs]
  ring

lemma factor_limit {ι : Type*} {L : Filter ι} {e : ι → ℝ} (b : ℝ)
    (he : Tendsto e L (𝓝 0)) : Tendsto (fun i => factor b (e i)) L (𝓝 1) := by
  have h := ((he.const_mul (W₁ b)).const_add 1).add ((he.pow 2).const_mul (W₂ b))
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,mul_zero,add_zero,add_zero] at h
  exact h

end ThreeBody.Release.Power
