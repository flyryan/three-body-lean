module

public import ThreeBody.SpaceFlyoutCoulombDelayLimit

/-! # Second differences separate the slow exterior growth at any fixed scale -/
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

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
lemma bend_lower (hd : ∀ᶠ t in atTop, HasDerivAt p (q t) t ∧
    HasDerivAt q (p₀ t) t) (hs : Tendsto p₀ atTop (𝓝 b))
    (ha : a < b) (hh : 0 < h) : ∀ᶠ t in atTop, a*h^2 ≤ bend h p t := by
  suffices hv : Lower p q a by
    filter_upwards [hv] with t ht
    exact (ht (t+2*h) (by linarith)).midpoint hh
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hd.and (hs.eventually (lt_mem_nhds ha)))
  filter_upwards [eventually_ge_atTop T] with s hm
  intro t _
  refine ⟨fun _ hu => (hT _ (hm.trans hu.1)).1.1,?_⟩
  intro i j hi hij _
  have hh : q i - a*i ≤ q j - a*j := by
    apply increase (p₀:=fun t => q t - a*t) hij
    intro u hu
    obtain ⟨⟨_,hx⟩,hy⟩ := hT u (hm.trans (hi.trans hu.1))
    exact ⟨_,hx.sub ((hasDerivAt_id' u).const_mul a),
      sub_nonneg.mpr (by rw [mul_one]; exact hy.le)⟩
  linarith only [hh]


lemma bend_converges (hd : ∀ᶠ t in atTop, HasDerivAt p (q t) t ∧
    HasDerivAt q (p₀ t) t) (hs : Tendsto p₀ atTop (𝓝 b)) (hh : 0 < h) :
    Tendsto (bend h p) atTop (𝓝 (b*h^2)) := by
  have hh2 := sq_pos_of_pos hh
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a,hl,hr⟩ := exists_between ((div_lt_iff₀ hh2).mpr hx)
    exact (bend_lower hd hs hr hh).mono fun _ hz => ((div_lt_iff₀ hh2).mp hl).trans_le hz
  have hu : ∀ᶠ t in atTop, HasDerivAt (fun t => -p t) (-q t) t ∧
      HasDerivAt (fun t => -q t) (-p₀ t) t :=
    hd.mono fun _ ht => ⟨ht.1.neg,ht.2.neg⟩
  obtain ⟨a,hl,hr⟩ := exists_between ((lt_div_iff₀ hh2).mpr hx)
  filter_upwards [bend_lower (q:=fun t => -q t) (p₀:=fun t => -p₀ t)
    hu hs.neg (neg_lt_neg hl) hh] with t ht
  have ha := (lt_div_iff₀ hh2).mp hr
  unfold bend at ht ⊢
  linarith only [ht,ha]

lemma Blur.scaled (h₀ : Tendsto p₀ atTop (𝓝 0))
    (hd : ∀ᶠ t in atTop, HasDerivAt p (q t) t ∧ HasDerivAt q (p₀ t) t)
    (hh : 0 < h) : Blur h p := by
  rw [Blur,←zero_mul (h^2)]
  exact bend_converges hd h₀ hh

lemma Blur.linear (hp : Tendsto (fun t => p t - a*t) atTop (𝓝 b)) (hh : 0 < h) :
    Blur h p := by
  exact ((calm_limit hp).midpoint hh).congr fun t => by unfold bend; ring

lemma Blur.sub (hp : Blur h p) (hq : Blur h q) : Blur h (fun t => p t-q t) := by
  rw [Blur,sub_bend]
  simpa only [sub_zero] using Tendsto.sub hp hq

end Echo

end Tidal.LongRange

end ThreeBody.Space
