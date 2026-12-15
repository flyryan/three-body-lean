module

public import ThreeBody.SpaceFlyoutCoulombTerminal

/-! # Uniqueness at infinity for two first-order components and a second-order one -/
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

lemma control_first (hp : ∀ t, 0 ≤ p t) (hx : Tendsto X atTop (𝓝 0))
    (hd : ∀ᶠ t in atTop, HasDerivAt X (Y t) t)
    (hy : (fun t : ℝ => t^3 • Y t) =O[atTop] p) : Controlled p X := by
  obtain ⟨c,hc,he⟩ := terminal_data hp hd hy
  filter_upwards [he,eventually_ge_atTop (6*c),eventually_ge_atTop (1:ℝ)] with T h h₀ h₁
  intro b hb hh t ht
  have hl := h b hb hh
  have hf := tail_bound (n:=2) (by decide) (one_pos.trans_le h₁) (mul_pos hc hb)
    hx (fun u hu => (hl u hu).1) (fun u hu => (hl u hu).2)
  exact (hf t ht).trans (tiny_after hb (h₁.trans ht) (h₀.trans ht) (by decide))

lemma control_second (hp : ∀ t, 0 ≤ p t) (hx : Tendsto X atTop (𝓝 0))
    (hy : Tendsto Y atTop (𝓝 0)) (hd : ∀ᶠ t in atTop, HasDerivAt X (Y t) t)
    (hd' : ∀ᶠ t in atTop, HasDerivAt Y (Z t) t)
    (hz : (fun t : ℝ => t^3 • Z t) =O[atTop] p) : Controlled p X := by
  obtain ⟨c,hc,he⟩ := terminal_data hp hd' hz
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp hd
  filter_upwards [he,eventually_ge_atTop (6*c),eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop t₀] with T h h₀ h₁ h₂
  intro b hb hh t ht
  have hl := h b hb hh
  have hf := tail_bound (n:=2) (by decide) (one_pos.trans_le h₁) (mul_pos hc hb)
    hy (fun u hu => (hl u hu).1) (fun u hu => (hl u hu).2)
  have hF := tail_bound (n:=1) (by decide) (one_pos.trans_le h₁) (mul_pos hc hb)
    hx (fun u hu => ht₀ u (h₂.trans hu)) hf
  exact (hF t ht).trans (tiny_after hb (h₁.trans ht) (h₀.trans ht) (by decide))

def defectSum (X Y Z : ℝ → E) (t : ℝ) := ‖X t‖ + ‖Y t‖ + ‖Z t‖

theorem contracts (hp : p = defectSum X Y Z) (h : Tendsto p atTop (𝓝 0))
    (hx : Controlled p X) (hy : Controlled p Y) (hz : Controlled p Z) :
    ∀ᶠ t in atTop, X t = 0 ∧ Y t = 0 ∧ Z t = 0 := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨T,hx,hy,hz,hs'⟩ := (hx.and (hy.and (hz.and (eventually_ge_atTop s)))).exists
  have hi (n : ℕ) : ∀ t ≥ T, p t ≤ (1/2:ℝ)^n := by
    induction n with
    | zero =>
      intro t ht
      rw [pow_zero]
      exact (hs t (hs'.trans ht)).le
    | succ n ih =>
      intro t ht
      have hh := hx ((1/2:ℝ)^n) (by positivity) ih t ht
      have hk := hy ((1/2:ℝ)^n) (by positivity) ih t ht
      have hm := hz ((1/2:ℝ)^n) (by positivity) ih t ht
      rw [hp,defectSum,pow_succ]
      linarith
  filter_upwards [eventually_ge_atTop T] with t ht
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he : p t ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hl
    (Eventually.of_forall fun n => hi n t ht)
  rw [hp,defectSum] at he
  have hX := norm_nonneg (X t)
  have hY := norm_nonneg (Y t)
  have hZ := norm_nonneg (Z t)
  exact ⟨norm_eq_zero.mp (by linarith),norm_eq_zero.mp (by linarith),
    norm_eq_zero.mp (by linarith)⟩

end Tidal.LongRange

end ThreeBody.Space
