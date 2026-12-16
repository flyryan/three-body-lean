module

public import ThreeBody.SpaceFlyoutCoulombImpactFinite

/-! # A binary contact in a full spatial Newtonian flight -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
/-- Put the body outside the colliding pair first. -/
structure Site (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (τ : ℝ) : Prop where
  flight : Flight M e D f
  here : τ ∈ D
  zero : lengthAt f τ = 0

def remainder (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  2*instant M e f t + Detection.effect M f t

lemma regular_rate (hz : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (lengthAt f) (pairing f t/lengthAt f t) t ∧
    HasDerivAt (pairing f) (gm M/lengthAt f t + remainder M e f t) t := by
  obtain ⟨_,hf,ha⟩ := hz.regular ho
  have he : 0 < ‖pair (f t)‖ := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  refine ⟨Burrau.radial_rate he (pair_deriv hf.hasDerivAt),?_⟩
  rw [remainder,RadialPhase.instant_eq hz ho,←add_assoc,add_comm (gm M/lengthAt f t)]
  exact Detection.virial hf.hasDerivAt ha he

namespace Site
variable (j : Site M e D f τ)
include j


lemma law : Physical M e f τ := j.flight.laws τ j.here

lemma same : (f τ).2.1 = (f τ).2.2 :=
  (sub_eq_zero.mp (norm_eq_zero.mp j.zero : (f τ).2.2 - (f τ).2.1 = 0)).symm

lemma separate : 0 < separation (f τ) := by
  have he : (f τ).2.2 ≠ (f τ).1 := by
    intro h
    have ha := j.law.apart
    simp [Masses.spread,Masses.relative,j.same,h] at ha
  rw [separation,j.same,min_self]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr he)

lemma vicinity :
    ∀ᶠ t in 𝓝[≠] τ, t ∈ D ∧ Physical M e f t ∧ Sundman.ordinary (f t) ∧
        0 < lengthAt f t := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (j.flight.isOpen.mem_nhds j.here),
    j.law.isolated] with t ht ho
  exact ⟨ht,j.flight.laws _ ht,ho,norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1⟩

lemma length : ContinuousAt (lengthAt f) τ :=
  (pair_cont.continuousAt.comp j.law.cont).norm

lemma length_zero : Tendsto (lengthAt f) (𝓝[≠] τ) (𝓝 0) :=
  j.zero ▸ j.length.tendsto.mono_left nhdsWithin_le_nhds

lemma exterior : ContinuousAt (fun u => RadialPhase.outside M (f u)) τ := by
  obtain ⟨ha,hb⟩ := lt_min_iff.mp j.separate
  have h := j.law.cont
  exact (continuousAt_const.div (h.snd.fst.sub h.fst).norm ha.ne').add
      (continuousAt_const.div (h.snd.snd.sub h.fst).norm hb.ne')

lemma energy : ContinuousAt (instant M e f) τ := by
  have hv := (Ejection.spectator_law j.flight j.here j.separate).continuousAt
  exact (continuousAt_const.add (continuousAt_const.mul
    ((continuousAt_const.mul j.exterior).sub ((hv.norm.pow 2).div_const 2)))).div_const _

lemma force : ContinuousAt (remainder M e f) τ :=
  (continuousAt_const.mul j.energy).add
    ((pair_cont.continuousAt.comp j.law.cont).inner (BoundedPair.field_continuous j.law j.separate))

lemma value : remainder M e f τ = 2*instant M e f τ := by
  rw [remainder,Detection.effect,show pair (f τ)=0 from norm_eq_zero.mp j.zero,inner_zero_left,
    add_zero]

end Site

end Impact

end Tidal.LongRange

end ThreeBody.Space
