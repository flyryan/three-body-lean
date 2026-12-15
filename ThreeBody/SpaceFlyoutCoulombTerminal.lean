module

public import ThreeBody.SpaceFlyoutCoulombEighth

/-! # Terminal estimates for components with zero final data -/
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

open Asymptotics
variable {p q m : ℝ → ℝ} {F H : ℝ → E}

lemma tail_bound (hn : 0 < n) (hT : 0 < T) (ha : 0 < a)
    (hx : Tendsto X atTop (𝓝 0))
    (hd : ∀ t ≥ T, HasDerivAt X (Y t) t)
    (hy : ∀ t ≥ T, ‖Y t‖ ≤ a/t^(n+1)) :
    ∀ t ≥ T, ‖X t‖ ≤ a/t^n := by
  obtain ⟨c,hc,hb⟩ := BoundedPair.power_tail (p:=fun t => t) (q:=fun _ => 1)
    hn ha one_pos (fun _ h => hT.trans_le h) tendsto_id (fun _ _ => le_rfl)
    (fun t _ => hasDerivAt_id' t) (fun t h => ⟨_,hd t h,hy t h⟩)
  have h := tendsto_nhds_unique hc hx
  subst c
  intro t ht
  have he := hb t ht
  rw [zero_sub,norm_neg,mul_one] at he
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht' := hT.trans_le ht
  exact he.trans (div_le_div_of_nonneg_left ha.le (by positivity)
    (le_mul_of_one_le_left (by positivity) hh))

def Controlled (p : ℝ → ℝ) (F : ℝ → E) :=
  ∀ᶠ T in atTop, ∀ b : ℝ, 0 < b → (∀ t ≥ T, p t ≤ b) → ∀ t ≥ T, ‖F t‖ ≤ b/6

lemma terminal_data (hp : ∀ t, 0 ≤ p t)
    (hd : ∀ᶠ t in atTop, HasDerivAt X (Y t) t)
    (hy : (fun t : ℝ => t^3 • Y t) =O[atTop] p) :
    ∃ c > 0, ∀ᶠ T in atTop, ∀ b : ℝ, 0 < b → (∀ t ≥ T, p t ≤ b) →
      ∀ t ≥ T, HasDerivAt X (Y t) t ∧ ‖Y t‖ ≤ c*b/t^3 := by
  obtain ⟨c,hc,he⟩ := hy.exists_pos
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp (hd.and (isBigOWith_iff.mp he))
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop t₀,eventually_gt_atTop (0:ℝ)] with T hT h
  intro b _ hb t hu
  obtain ⟨hd,hv⟩ := ht t (hT.trans hu)
  have hu' := h.trans_le hu
  refine ⟨hd,?_⟩
  rw [norm_smul_of_nonneg (pow_pos hu' _).le,Real.norm_of_nonneg (hp t)] at hv
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hv.trans (mul_le_mul_of_nonneg_left (hb t hu) hc.le)

lemma tiny_after (hb : 0 < b) (ht : 1 ≤ t) (hh : 6*c ≤ t) (hn : 0 < n) :
    c*b/t^n ≤ b/6 := by
  have h : 0 < t := one_pos.trans_le ht
  have he := hh.trans (le_self_pow₀ ht hn.ne')
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left he hb.le]

end Tidal.LongRange

end ThreeBody.Space
