module

public import ThreeBody.SpaceFlyoutLongest

public import ThreeBody.SpaceFlyoutCoulombSample

/-! # A bounded observation gap cannot hide escapes or returns -/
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

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

variable {σ y₀ r₀ p₁ p₂ : ℝ → ℝ} {K H₀ : ℝ}

/-- A bounded value is followed by a bounded interval of values, uniformly in the date. -/
def Within (p : ℝ → ℝ) : Prop :=
  ∀ a c, ∃ b : ℝ, ∀ s t, 0 ≤ s → s ≤ t → t ≤ s+c → p s ≤ a → p t ≤ b

lemma no_linear (hd : ¬Tendsto (inertiaAt M f) atTop atTop) (D : Set ℝ) :
    ¬ Ejection.AnyExit D f := by
  intro h
  obtain ⟨T,c,hc,_,hs⟩ := h.linear
  apply hd
  apply (divergent_iff M f).mpr
  exact tendsto_atTop_mono' (f₁:=fun t => c*t) atTop
    (eventually_atTop.2 ⟨T,hs⟩) (tendsto_id.const_mul_atTop hc)

lemma short_span (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
    (hh : ¬Tendsto (inertiaAt M f) atTop atTop) : Within (spanAt f) := by
  have he := negative H hd hh
  let L := Ejection.scale M (M.energyOf Q V)
  intro a c
  let b := Detection.height (a-2*L)+Detection.slope M*c
  refine ⟨3*L+(1+b^2),?_⟩
  intro s t hs ht hc ha
  have hi := Ejection.diameter_control (Ejection.journey H)
    (Ejection.short_of_negative M he) (no_linear hh D) (hd hs) (hd (hs.trans ht)) ht
  have hx : Detection.height (spanAt f t-3*L) ≤ b :=
    hi.trans (add_le_add (Ejection.height_mono (sub_le_sub_right ha _))
      (mul_le_mul_of_nonneg_left (by linarith only [hc]) (Detection.slope_pos M).le))
  have hu := (Ejection.cube_height _).trans
    (pow_le_pow_left₀ (Detection.height_nonneg _) hx 2)
  have hw : spanAt f t-3*L ≤ 1+b^2 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    exact hu.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right (sq_nonneg b)) (by decide)))
  linarith only [hw]

theorem coverage (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
    (hh : ¬Tendsto (inertiaAt M f) atTop atTop) : Within (inertiaAt M f) := by
  intro a c
  obtain ⟨b,hb⟩ := short_span H hd hh (fromSize M a) c
  exact ⟨fromSpan M b,fun s t hs ht hc ha => of_span M
    (hb s t hs ht hc (of_size ha))⟩

namespace Sample

variable (sam : Sample p p₁ σ K)
include sam

lemma preserves_limited (h : Limited p) : Limited p₁ := by
  obtain ⟨b,hb⟩ := h
  exact ⟨_,(sam.clock.eventually hb).mp (sam.upper b)⟩

lemma preserves_divergence (h : Tendsto p atTop atTop) : Tendsto p₁ atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [sam.lower a,(h.comp sam.clock).eventually
    (eventually_gt_atTop (max 0 (2*a+2*K+K^2)))] with t hl ht
  exact le_of_not_gt fun hv => ht.not_ge (hl hv.le)

lemma recovers_limited (hw : Within p) (h : Limited p₁) : Limited p := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hw (max 0 (2*a+2*K+K^2)) (2*K)
  obtain ⟨S,hS⟩ := eventually_atTop.1 (sam.time.and (ha.mp (sam.lower a)))
  refine ⟨b,?_⟩
  filter_upwards [eventually_ge_atTop (S+K),eventually_ge_atTop (2*K)] with t ht hk
  obtain ⟨hu,hv⟩ := hS (t-K) (by linarith only [ht])
  obtain ⟨hu,hl⟩ := abs_le.mp hu
  exact hb (σ (t-K)) t (by linarith) (by linarith) (by linarith) hv

lemma recovers_divergence (hw : Within p) (h : Tendsto p₁ atTop atTop) :
    Tendsto p atTop atTop := by
  apply tendsto_atTop.2
  intro a
  obtain ⟨b,hb⟩ := hw a (2*K)
  obtain ⟨S,hS⟩ := eventually_atTop.1 (sam.time.and ((sam.upper b).and
    (h.eventually (eventually_gt_atTop (b+K*(1+√b))))))
  filter_upwards [eventually_ge_atTop (S-K),eventually_ge_atTop (0:ℝ)] with t ht hk
  obtain ⟨hu,hv,hh⟩ := hS (t+K) (by linarith only [ht])
  obtain ⟨hu,hl⟩ := abs_le.mp hu
  exact le_of_not_gt fun hc => hh.not_ge (hv (hb t (σ (t+K)) hk (by linarith) (by linarith) hc.le))

theorem preserves_visits (hw : Within p) (h : Visits p) : Visits p₁ := by
  rw [visits_iff] at h ⊢
  exact ⟨fun hh => h.1 (sam.recovers_limited hw hh),
    fun hh => h.2 (sam.recovers_divergence hw hh)⟩

end Sample

end Inertia

end Tidal.LongRange

end ThreeBody.Space
