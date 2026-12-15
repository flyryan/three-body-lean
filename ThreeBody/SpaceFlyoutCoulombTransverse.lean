module

public import ThreeBody.SpaceFlyoutCoulombWeights

/-! # Acceleration normal to the exterior velocity -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open RadialPhase (lenz reaction response Leg Close instant)
open Scattering (Decay Tracks)
open Flyout (left right)
open Average (secant)
variable {l : Filter ℝ} {k : ℝ}

lemma scalar_tail {x y : ℝ → ℝ} (hd : ‖d‖ = 1) (hn : 0 < n)
    (h₀ : Tendsto x atTop (𝓝 b)) (he : ∀ᶠ t in atTop, HasDerivAt x (y t) t)
    (hy : Tendsto (fun t => t^(n+1)*y t) atTop (𝓝 a)) :
    Tendsto (fun t => t^n*(x t-b)) atTop (𝓝 (-(n:ℝ)⁻¹*a)) := by
  have hl := tail (Y:=fun t => y t • d) hn (h₀.smul_const d)
    (he.mono fun _ ht => ht.smul_const d) (by
      simpa only [smul_smul] using hy.smul_const d)
  have hx := hl.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=d))
  simpa only [←sub_smul,smul_smul,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hd,one_pow,mul_one] using hx

lemma vanishes_bounded {m : ℝ → ℝ} {v : ℝ → E}
    (hm : Tendsto m atTop (𝓝 0)) (hv : Decay 0 v) :
    Tendsto (fun t => m t • v t) atTop (𝓝 0) := by
  obtain ⟨b,_,hb⟩ := hv
  refine squeeze_zero_norm' (a:=fun t => ‖m t‖*b) ?_ ?_
  · filter_upwards [hb] with t ht
    rw [pow_zero,div_one] at ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  simpa only [norm_zero,zero_mul] using hm.norm.mul_const b

lemma change_real {a b X : ℝ → ℝ} (n : ℕ) (hb : Tendsto b atTop atTop)
    (hr : Tendsto (fun t => a t/b t) atTop (𝓝 1))
    (hp : Tendsto (fun t => (b t)^n * X t) atTop (𝓝 c)) :
    Tendsto (fun t => (a t)^n * X t) atTop (𝓝 c) := by
  have hh := (hr.pow n).mul hp
  rw [one_pow,one_mul] at hh
  apply hh.congr'
  filter_upwards [hb.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  rw [←mul_assoc,div_pow,div_mul_cancel₀ _ (pow_pos ht n).ne']

def drop (g : Frame M f) := ⟪g.B,g.d⟫

variable (g : Frame M f)

lemma Frame.side (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => ⟪jacobi M f t,g.d⟫) atTop (𝓝 (drop g)) := by
  have ht : Tendsto (fun t => jacobi M f t - g.u t • g.W) atTop (𝓝 g.B) := g.endpt
  simpa only [drop,inner_sub_left,real_inner_smul_left,ho,mul_zero,sub_zero] using
    ht.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=g.d))

lemma Frame.normal_force (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => t^3*⟪force M f t,g.d⟫) atTop (𝓝 (-shift M g.W*drop g)) := by
  obtain ⟨hp,hq⟩ := g.weights
  have he := hq.const_mul (left M*right M)
  rw [mul_zero] at he
  have hh := (vanishes_bounded he g.pair_bound).inner (𝕜:=ℝ)
    (tendsto_const_nhds (x:=g.d))
  have ha := ((hp.mul (g.side ho)).neg.add hh).const_mul (M.G*M.total)
  rw [inner_zero_left,add_zero,show M.G*M.total*(-((‖g.W‖^3)⁻¹*drop g)) =
    -shift M g.W*drop g by rw [shift];ring] at ha
  apply change_real (a:=fun t => t) (b:=g.u) (X:=fun t => ⟪force M f t,g.d⟫)
    3 g.top (clock_ratio M g.W)
  apply ha.congr'
  filter_upwards [g.top.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  rw [←real_inner_smul_left (force M f t) g.d,force,force_scaled M _ ht]
  simp only [jacobi,real_inner_smul_left,inner_add_left,inner_neg_left]

lemma Frame.normal_speed (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => t^2*⟪deriv (jacobi M f) t,g.d⟫) atTop (𝓝 (shift M g.W*drop g/2)) := by
  have h := g.outer.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=g.d))
  rw [ho] at h
  have ha := scalar_tail (n:=2) (y:=fun t => ⟪force M f t,g.d⟫) g.unit
    (by decide) h (by
      filter_upwards [motion g.law g.tail.outcome] with t ht
      simpa only [inner_zero_right,add_zero,zero_add] using
        ht.2.inner ℝ (hasDerivAt_const t g.d)) (g.normal_force ho)
  rw [show -((2:ℕ):ℝ)⁻¹*(-shift M g.W*drop g) = shift M g.W*drop g/2 by
    norm_num;ring] at ha
  simpa only [sub_zero] using ha

theorem Frame.normal_offset (ho : ⟪g.W,g.d⟫ = 0) :
    Tendsto (fun t => g.u t*(⟪jacobi M f t,g.d⟫-drop g)) atTop
      (𝓝 (-(shift M g.W*drop g)/2)) := by
  have ha := scalar_tail (n:=1) (y:=fun t => ⟪deriv (jacobi M f) t,g.d⟫) g.unit
    one_pos (g.side ho) (by
      filter_upwards [motion g.law g.tail.outcome] with t ht
      simpa only [inner_zero_right,add_zero,zero_add] using
        ht.1.inner ℝ (hasDerivAt_const t g.d)) (g.normal_speed ho)
  have hh := (epoch_ratio M g.W).mul ha
  rw [one_mul,show -((1:ℕ):ℝ)⁻¹*(shift M g.W*drop g/2) = -(shift M g.W*drop g)/2 by
    norm_num;ring] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [pow_one,←mul_assoc,div_mul_cancel₀ _ ht.ne']
  rfl

end Tidal.LongRange

end ThreeBody.Space
