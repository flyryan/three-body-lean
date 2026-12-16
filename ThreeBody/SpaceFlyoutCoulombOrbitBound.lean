module

public import ThreeBody.SpaceFlyoutCoulombOrbitScale

/-! # Bounds that do not require any minimum separation -/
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
/-- The identities used off collision are combined with the vanishing
factor r at a collision. No derivative of the orbit at contact is assumed. -/
structure Safe (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) : Prop where
  law : Physical M e f t
  far : 0 < separation (f t)
  neg : instant M e f t < 0

lemma Ray.safe (j : Ray M e D f W) : ∀ᶠ t in atTop, Safe M e f t :=
  (j.live.and j.inward).mono fun _ h => ⟨j.flow.laws _ h.1.1,h.1.2,h.2⟩

lemma Ray.safe_near (j : Ray M e D f W) :
    ∀ᶠ t in atTop, ∀ᶠ u in 𝓝 t, Safe M e f u := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 j.safe
  exact (eventually_gt_atTop T).mono fun t ht =>
    (eventually_gt_nhds ht).mono fun _ hu => hT _ hu.le

lemma Ray.size (j : Ray M e D f W) : Decay 0 (rel f) := by
  obtain ⟨b,_,hb⟩ := j.small
  exact limited (b:=b) hb

lemma Ray.distance (j : Ray M e D f W) : Decay 0 (lengthAt f) := j.size.norm

namespace Safe
variable (z₀ : Safe M e f t)
include z₀

lemma state (ho : Sundman.ordinary (f t)) :
    Scattering.BoundState (gm M) (rel f t) (velPair f t) := by
  have ha := z₀.neg
  rw [RadialPhase.instant_eq z₀.law ho,specific] at ha
  refine ⟨gm_pos M,norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1,?_⟩
  rw [rel,velPair,mul_div_assoc]
  linarith only [ha]

lemma contact (ho : ¬ Sundman.ordinary (f t)) : lengthAt f t = 0 := by
  by_contra he
  exact ho (Ejection.outside_regular z₀.far
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)))

lemma speed : lengthAt f t * ‖velPair f t‖^2 ≤ 2*gm M := by
  by_cases ho : Sundman.ordinary (f t)
  · have hs := (z₀.state ho).identity
    change ‖rel f t‖ * _ ≤ _
    rw [←hs]
    nlinarith only [mul_nonneg (norm_nonneg (rel f t))
      (sq_nonneg (Scattering.root (gm M) (rel f t) (velPair f t)))]
  rw [z₀.contact ho,zero_mul]
  exact (mul_pos two_pos (gm_pos M)).le

lemma relative_speed :
    (lengthAt f t*‖velPair f t‖)^2 ≤ lengthAt f t*(2*gm M) := by
  rw [mul_pow,sq (lengthAt _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left z₀.speed (norm_nonneg _)

lemma virial (ho : Sundman.ordinary (f t)) :
    HasDerivAt (pairing f)
      (2*instant M e f t+gm M/lengthAt f t+Detection.effect M f t) t := by
  obtain ⟨_,hf,ha⟩ := z₀.law.regular ho
  rw [RadialPhase.instant_eq z₀.law ho]
  exact Detection.virial hf.hasDerivAt ha (norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1)

end Safe

lemma Ray.relative_speed (j : Ray M e D f W) :
    Decay 0 (fun t => lengthAt f t*‖velPair f t‖) := by
  obtain ⟨b,hb,hl⟩ := j.small
  apply limited (b:=√(b*(2*gm M)))
  filter_upwards [j.safe,hl] with t ht hu
  refine Real.le_sqrt_of_sq_le ?_
  rw [Real.norm_eq_abs,sq_abs]
  exact ht.relative_speed.trans (mul_le_mul_of_nonneg_right hu (mul_pos two_pos (gm_pos M)).le)

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
