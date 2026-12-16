module

public import ThreeBody.SpaceFlyoutCoulombOrbitBound

/-! # Removing the apparent singularity of inner velocity multiplied by separation -/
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
structure Regular (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (t : ℝ) : Prop
    extends Safe M e f t where
  flow : Flight M e D f
  here : t ∈ D
  near : ∀ᶠ u in 𝓝 t, Safe M e f u

lemma Ray.regular (j : Ray M e D f W) : ∀ᶠ t in atTop, Regular M e D f t :=
  (j.live.and (j.safe.and j.safe_near)).mono fun _ ht => ⟨ht.2.1,j.flow,ht.1.1,ht.2.2⟩

namespace Regular
variable (j : Regular M e D f t)
include j

lemma position : ContinuousAt (rel f) t := pair_cont.continuousAt.comp j.law.cont
lemma distance : ContinuousAt (lengthAt f) t := j.position.norm

lemma energy : ContinuousAt (instant M e f) t := by
  obtain ⟨ha,hb⟩ := lt_min_iff.mp j.far
  have h := j.law.cont
  have ho : ContinuousAt (fun u => RadialPhase.outside M (f u)) t :=
    (continuousAt_const.div (h.snd.fst.sub h.fst).norm ha.ne').add
      (continuousAt_const.div (h.snd.snd.sub h.fst).norm hb.ne')
  have hv := (Ejection.spectator_law j.flow j.here j.far).continuousAt
  exact (continuousAt_const.add (continuousAt_const.mul
    ((continuousAt_const.mul ho).sub ((hv.norm.pow 2).div_const 2)))).div_const _

lemma local_scale : ContinuousAt (localScale M e f) t :=
  (continuousAt_const.mul j.energy).sqrt

lemma slow_product (hz : lengthAt f t = 0) :
    Tendsto (fun s => lengthAt f s*‖velPair f s‖) (𝓝 t) (𝓝 0) := by
  refine squeeze_zero_norm' (a:=fun s => √(lengthAt f s*(2*gm M))) ?_ ?_
  · filter_upwards [j.near] with u hu
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact hu.relative_speed
  simpa only [hz,zero_mul,Real.sqrt_zero] using
    (j.distance.tendsto.mul_const (2*gm M)).sqrt

lemma radial : ContinuousAt (pairing f) t := by
  by_cases ho : Sundman.ordinary (f t)
  · exact (j.virial ho).continuousAt
  have hz := j.contact ho
  rw [ContinuousAt,RadialPhase.pairing_zero hz]
  refine squeeze_zero_norm' (Eventually.of_forall fun s => ?_) (j.slow_product hz)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

lemma velocity : ContinuousAt (fun s => lengthAt f s • velPair f s) t := by
  by_cases ho : Sundman.ordinary (f t)
  · exact j.distance.smul (pair_deriv (j.law.regular ho).2.2).continuousAt
  have hz := j.contact ho
  rw [ContinuousAt,hz,zero_smul]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ((j.slow_product hz).congr fun s => ?_)
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ lengthAt f s from norm_nonneg _)]

lemma fast (hz : lengthAt f t = 0) :
    ∀ᶠ s in 𝓝[≠] t, |s-t| ≤ |pairing f s| := by
  apply RadialPhase.steep_near j.radial (RadialPhase.pairing_zero hz)
  have hi : ContinuousAt (Detection.effect M f) t :=
    j.position.inner (BoundedPair.field_continuous j.law j.far)
  have hc : ContinuousAt (fun s =>
      (1-2*instant M e f s - Detection.effect M f s)*lengthAt f s) t :=
    ((continuousAt_const.sub (continuousAt_const.mul j.energy)).sub hi).mul j.distance
  have hk : (1-2*instant M e f t - Detection.effect M f t)*lengthAt f t < gm M := by
    rw [hz,mul_zero]
    exact gm_pos M
  filter_upwards [mem_nhdsWithin_of_mem_nhds j.near,j.law.isolated,
    mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds hk))] with s hs ho hu
  have hr : 0 < lengthAt f s := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  refine ⟨_,hs.virial ho,?_⟩
  linarith only [(lt_div_iff₀ hr).mpr hu]

end Regular

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
