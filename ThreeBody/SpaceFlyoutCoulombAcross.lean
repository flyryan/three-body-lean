module

public import ThreeBody.SpaceFlyoutCoulombOrbitFrame

/-! # Integrating a decaying perturbation through any number of isolated contacts -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {m m' : ℝ → H} {good : ℝ → Prop}

lemma across (hp : Sundman.Pieces t good) (hs : 0 < s) (ht : s ≤ t)
    (hc : 0 ≤ c) (hm : ∀ u ∈ Icc s t, ContinuousAt m u)
    (hd : ∀ u ∈ Ioo s t, good u → ∃ b, HasDerivAt m b u ∧ ‖b‖ ≤ c/u^2) :
    ‖m t - m s‖ ≤ c/s := by
  let w := m t - m s
  by_cases hw : w = 0
  · change ‖w‖ ≤ _
    rw [hw,norm_zero]
    positivity
  have proj : ⟪w,m t⟫ + ‖w‖*(c/t) ≤ ⟪w,m s⟫ + ‖w‖*(c/s) := by
    apply neg_le_neg_iff.mp
    apply hp.compare (f:=fun u => -(⟪w,m u⟫+‖w‖*(c/u))) hs.le le_rfl ht
    · intro u hu
      have hu' := hs.trans_le hu.1
      exact ((continuousAt_const.inner (hm u hu)).add
        (continuousAt_const.mul (continuousAt_const.div continuousAt_id hu'.ne'))).neg.continuousWithinAt
    intro u hu h
    obtain ⟨b,hb,hb'⟩ := hd _ hu h
    have hd₀ : HasDerivAt (fun v => c/v) (-(c/u^2)) u := by
      simpa only [Nat.cast_one,div_one,pow_one] using
        Scattering.inverse_deriv (n:=1) (by decide) (hs.trans hu.1) c
    have hk : HasDerivAt (fun v => ⟪w,m v⟫) ⟪w,b⟫ u := by
      simpa using (hasDerivAt_const u w).inner ℝ hb
    refine ⟨_,?_,(hk.add (hd₀.const_mul ‖w‖)).neg⟩
    have hh := ((le_abs_self _).trans (abs_real_inner_le_norm w b)).trans
      (mul_le_mul_of_nonneg_left hb' (norm_nonneg w))
    linarith only [hh]
  have he : ⟪w,m t⟫ - ⟪w,m s⟫ = ‖w‖^2 := by
    rw [←inner_sub_right]; exact real_inner_self_eq_norm_sq w
  change ‖w‖ ≤ _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hw)
  linarith only [he,proj,mul_nonneg (norm_nonneg w)
    (div_nonneg hc (hs.le.trans ht))]

theorem through [CompleteSpace H] (hp : ∀ T, Sundman.Pieces T good)
    (hc : ∀ᶠ t in atTop, ContinuousAt m t)
    (hd : ∀ᶠ t in atTop, good t → HasDerivAt m (m' t) t)
    (hb : Decay 2 m') :
    ∃ w : H, Tracks 1 m (fun _ => w) := by
  obtain ⟨b,hb,hg⟩ := hb
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((eventually_gt_atTop (0:ℝ)).and (hc.and (hd.and hg)))
  obtain ⟨w,_,hw⟩ := limit_control (T:=T) (m:=m) (tendsto_id.const_div_atTop b) (by
    intro s t hs ht
    apply across (hp t) (hT _ hs).1 ht hb (fun u hu => (hT _ (hs.trans hu.1)).2.1)
    intro u hu ho
    obtain ⟨_,_,hu',hu''⟩ := hT _ (hs.trans hu.1.le)
    exact ⟨_,hu' ho,hu''⟩)
  refine ⟨w,b,hb,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  rw [pow_one,norm_sub_rev]
  exact hw t ht

end

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
