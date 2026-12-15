module

public import ThreeBody.SpaceFlyoutRadialPairing

/-! # A scaled eccentric anomaly with a continuous error term -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
namespace Frequency
variable (g : Frequency M f)

/-- Scale with the limiting semimajor axis, even before reaching the limit. -/
def cosine (t : ℝ) := 1 - (g.root^2/gm M)*lengthAt f t
def sine (t : ℝ) := (g.root/gm M)*pairing f t
def defect (t : ℝ) := (g.root/gm M) *
  (2*(instant M g.e f t - (-(g.root^2)/2)) + Detection.effect M f t)
def rapid (t : ℝ) := g.root / lengthAt f t

lemma cosine_cont (ht : g.T ≤ t) : ContinuousAt g.cosine t :=
  continuousAt_const.sub (continuousAt_const.mul (g.length_cont ht))

lemma sine_cont (ht : g.T < t) : ContinuousAt g.sine t :=
  continuousAt_const.mul (g.pairing_cont ht)

lemma defect_cont (ht : g.T ≤ t) : ContinuousAt g.defect t := by
  have h := g.physical ht
  have hi : ContinuousAt (Detection.effect M f) t :=
    (pair_cont.continuousAt.comp h.cont).inner
      (BoundedPair.field_continuous h (g.separation_pos ht))
  exact continuousAt_const.mul
    ((continuousAt_const.mul ((g.instant_cont ht).sub continuousAt_const)).add hi)

lemma cosine_bound : Decay 0 g.cosine :=
  (fixed 1).sub (g.distances.const_mul _)

lemma sine_bound : Decay 0 g.sine := g.radial_pairing.const_mul _

lemma defect_bound : Decay 3 g.defect := by
  have hd : Decay 3 (fun t => instant M g.e f t - (-(g.root^2)/2)) := g.energy
  exact ((hd.const_mul 2).add (g.pair_bound.inner g.tide)).const_mul _

lemma cosine_rate (ht : g.T ≤ t) (ho : Sundman.ordinary (f t)) :
    HasDerivAt g.cosine (-(g.rapid t)*g.sine t) t := by
  have h : HasDerivAt (lengthAt f) (pairing f t / lengthAt f t) t :=
    BoundedPair.length_rate (g.physical ht) ho
  convert! (((h.const_mul (g.root^2/gm M)).const_sub 1)) using 1
  unfold rapid sine
  ring

lemma sine_rate (ht : g.T ≤ t) (ho : Sundman.ordinary (f t)) :
    HasDerivAt g.sine (g.rapid t*g.cosine t + g.defect t) t := by
  have hk := gm_pos M
  have hp : 0 < lengthAt f t := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  convert! (g.pairing_rate ht ho).const_mul (g.root/gm M) using 1
  unfold rapid cosine defect
  field_simp
  ring

lemma cancellation (ho : Sundman.ordinary (f t)) :
    g.rapid t*(1-g.cosine t) = g.periodRate := by
  have hp : 0 < lengthAt f t := norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1
  have hk := gm_pos M
  unfold rapid cosine periodRate
  field_simp
  ring

lemma radius_formula (t : ℝ) :
    lengthAt f t = g.axis*(1-g.cosine t) := by
  have hl := g.positive
  have hk := gm_pos M
  unfold cosine axis
  field_simp
  ring

end Frequency

end RadialPhase
end Tidal

end ThreeBody.Space
