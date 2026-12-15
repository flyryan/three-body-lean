module

public import ThreeBody.SpaceFlyoutCoulombSecants

/-! # Bounded functions with vanishing curvature vary slowly on finite windows -/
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
def Lower (p q : ℝ → ℝ) (a : ℝ) :=
  ∀ᶠ s in atTop, ∀ t ≥ s, Bent p q a s t

def Finite (p : ℝ → ℝ) :=
  ∃ b ≥ 0, ∀ᶠ t in atTop, |p t| ≤ b

def Calm (p : ℝ → ℝ) :=
  ∀ h ≥ 0, Tendsto (fun t => p (t+h) - p t) atTop (𝓝 0)

lemma speed_cap (hp : ∀ᶠ t in atTop, |p t| ≤ b) (hc : Lower p q a) (hl : 0 < l) :
    ∀ᶠ t in atTop, |q t| ≤ 2*b/l-a*l/2 := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hp.and hc)
  filter_upwards [eventually_ge_atTop (T+l)] with t ht
  have hm := hT (t-l) (by linarith)
  have hn := hT t (by linarith)
  have hh := hT (t+l) (by linarith)
  have ha := (hm.2 _ (show t-l ≤ t by linarith)).across (by linarith)
  have hd := (hn.2 _ (show t ≤ t+l by linarith)).across (by linarith)
  have hi := (abs_le.mp hn.1).1
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hl
    rw [neg_mul,sub_mul,div_mul_cancel₀ _ hl.ne']
    linarith only [ha.2,hi,(abs_le.mp hm.1).2]
  apply le_of_mul_le_mul_right _ hl
  rw [sub_mul,div_mul_cancel₀ _ hl.ne']
  linarith only [hd.1,hi,(abs_le.mp hh.1).2]

lemma lower_smooth (hd : ∀ᶠ t in atTop, HasDerivAt p (q t) t ∧
    HasDerivAt q (p₀ t) t) (hs : Tendsto p₀ atTop (𝓝 0))
    (ha : a < 0) : Lower p q a := by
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

lemma speed_zero (hp : Finite p)
    (hc : ∀ a < 0, Lower p q a) : Tendsto q atTop (𝓝 0) := by
  obtain ⟨b,hb,hp⟩ := hp
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let l := (4*b+1)/ε
  have hl : 0 < l := by unfold l; positivity
  have hz : l*ε = 4*b+1 := div_mul_cancel₀ _ hε.ne'
  filter_upwards [speed_cap hp (hc (-ε/l) (div_neg_of_neg_of_pos
    (neg_neg_of_pos hε) hl)) hl] with t ht
  rw [Real.dist_eq,sub_zero]
  apply ht.trans_lt
  apply lt_of_mul_lt_mul_right _ hl.le
  rw [sub_mul,div_mul_cancel₀ _ hl.ne',div_mul_cancel₀ _ hl.ne']
  linarith only [hz]

end Echo

end Tidal.LongRange

end ThreeBody.Space
