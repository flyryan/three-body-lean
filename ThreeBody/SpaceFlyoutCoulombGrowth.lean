module

public import ThreeBody.SpaceFlyoutCoulombVirial

/-! # Expansion in every complete nonnegative-energy future -/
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

namespace Forward
variable (j : Forward M e D f)

lemma slope (M : Masses) (ho : Sundman.ordinary (f t)) :
    kappa M ≤ M.binding (f t) * radiusAt M f t :=
  Sundman.minimum M ho

include j

lemma momentum (hs : 0 ≤ s) (hst : s ≤ t) : dilationAt M f s ≤ dilationAt M f t := by
  apply j.compare hs hst fun _ ht => j.dil_cont (hs.trans ht.1)
  intro u hu ho
  exact ⟨_,add_nonneg (mul_nonneg two_pos.le j.energy)
    (Sundman.binding_pos M ho).le,j.dil_rate (hs.trans hu.1.le) ho⟩

lemma rise (hs : 0 ≤ s) (hst : s ≤ t) :
    inertiaAt M f s + 2*dilationAt M f s*(t-s) ≤ inertiaAt M f t := by
  have hi : inertiaAt M f s - 2*dilationAt M f s*s ≤
      inertiaAt M f t - 2*dilationAt M f s*t := by
    apply j.compare (p:=fun u => inertiaAt M f u-2*dilationAt M f s*u) hs hst
    · exact fun _ hu => (j.size_rate (hs.trans hu.1)).continuousAt.sub
        (continuousAt_const.mul continuousAt_id)
    intro u hu _
    refine ⟨_,?_,(j.size_rate (hs.trans hu.1.le)).sub
      ((hasDerivAt_id' u).const_mul (2*dilationAt M f s))⟩
    linarith only [j.momentum hs hu.1.le]
  linarith only [hi]

lemma expands : ∃ t ≥ 0, 0 < dilationAt M f t := by
  by_contra! hn
  have hsmall (t : ℝ) (ht : 0 ≤ t) : radiusAt M f t ≤ radiusAt M f 0 := by
    apply neg_le_neg_iff.mp
    apply j.compare (p:=fun t => -radiusAt M f t) le_rfl ht
    · exact fun _ hu => (j.radius_rate hu.1).continuousAt.neg
    intro s hs _
    exact ⟨_,neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hn _ hs.1.le)
      (j.rad_pos hs.1.le).le),(j.radius_rate hs.1.le).neg⟩
  let a := kappa M / radiusAt M f 0
  have ha : 0 < a := div_pos (kappa_pos M) (j.rad_pos le_rfl)
  obtain ⟨t,ht,hl⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_gt_atTop (-dilationAt M f 0/a))).exists
  have hr : dilationAt M f 0-a*0 ≤ dilationAt M f t-a*t := by
    apply j.compare (p:=fun u => dilationAt M f u-a*u) le_rfl ht
    · exact fun _ hu => (j.dil_cont hu.1).sub (continuousAt_const.mul continuousAt_id)
    intro u hu ho
    have he : a ≤ M.binding (f u) := (div_le_iff₀ (j.rad_pos le_rfl)).mpr
      ((slope M ho).trans
        (mul_le_mul_of_nonneg_left (hsmall u hu.1.le) (Sundman.binding_pos M ho).le))
    refine ⟨_,?_,(j.dil_rate hu.1.le ho).sub ((hasDerivAt_id' u).const_mul a)⟩
    linarith only [j.energy,he]
  linarith only [hr,(div_lt_iff₀ ha).mp hl,hn _ ht]

lemma expanding : ∀ᶠ t in atTop, 0 < dilationAt M f t := by
  obtain ⟨s,hs,hp⟩ := j.expands
  exact (eventually_ge_atTop s).mono fun _ ht => hp.trans_le (j.momentum hs ht)

lemma unbounded : Tendsto (radiusAt M f) atTop atTop := by
  obtain ⟨s,hs,hp⟩ := j.expands
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop s,eventually_ge_atTop
    (s + b^2/(2*dilationAt M f s))] with t ht hu
  apply le_of_sq_le_sq _ (j.rad_pos (hs.trans ht)).le
  rw [j.rad_sq (hs.trans ht)]
  apply le_trans _ (j.rise hs ht)
  have hl : b^2 ≤ (t-s)*(2*dilationAt M f s) :=
    (div_le_iff₀ (mul_pos two_pos hp)).mp (by linarith only [hu])
  linarith only [hl,j.pos hs]

end Forward

end Tidal.LongRange

end ThreeBody.Space
