module

public import ThreeBody.SpatialPassageFrame
public import ThreeBody.SpaceFlyoutShootPlane

/-! # Why two velocity limits cannot occur for a planar departure -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Scattering (Binary Quantified)
variable {X Y : ℝ → E}

open Shooting (planar)

def coplanar (M : Masses) (f : ℝ → Triple3) : Prop :=
  ∀ᶠ t in atTop, ⟪moment (Flyout.offset M (deriv f t)) (pair (f t)),pair (deriv f t)⟫ = 0

lemma zero_coord (M : Masses) (h : planar P) : Flyout.offset M P 2 = 0 := by
  have hh := congrArg (fun Z => Flyout.offset M Z 2) h
  simp [Ejection.Frame.send,Shooting.mirror,Flyout.offset,pair] at hh ⊢
  linarith

lemma flat_launch (H : MaximalFlight M Q V D f) (h : Detection.Hyperbolic M D f)
    (hq : planar Q) (hv : planar V) : coplanar M f := by
  filter_upwards [(Scattering.quantified H h).1] with t ht
  have hP := Shooting.plane_preserved H hq hv ht
  have hV := Shooting.velocity_planar H hq hv ht
  exact horizontal (zero_coord M hV) (Shooting.pair_planar hP) (Shooting.pair_planar hV)

lemma at_periods {F Z : ℝ → E} (hp : Function.Periodic Z T) (ht : 0 < T)
    (hz : Tendsto (fun t => F t - Z t) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => F (n • T)) atTop (𝓝 (Z 0)) := by
  have hs : Tendsto (fun n : ℕ => n • T) atTop atTop := by
    simp only [nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have hh (n : ℕ) : Z (n • T) = Z 0 := by simpa only [zero_add] using hp.nsmul n 0
  simpa only [Function.comp_def,hh,sub_add_cancel,zero_add] using! (hz.comp hs).add_const (Z 0)

theorem excludes (g : Comparison M f X Y W T) (hp : coplanar M f) : ¬ Circle X W := by
  intro hh
  have hs : Tendsto (fun n : ℕ => n • T) atTop atTop := by
    simp only [nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const g.law.duration
  have hx := at_periods (Z:=X) (fun t => (g.law.cycle t).1) g.law.duration g.position
  have hy := at_periods (Z:=Y) (fun t => (g.law.cycle t).2) g.law.duration g.velocity
  have hm := Average.cross_cont.continuousAt.tendsto.comp ((g.speed.comp hs).prodMk_nhds hx)
  have hl : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (⟪moment W (X 0),Y 0⟫)) :=
    (hm.inner hy).congr' (hs.eventually hp)
  exact perpendicular_frame g hh 0 (tendsto_nhds_unique hl tendsto_const_nhds)

theorem planar_failure (H : MaximalFlight M Q V D f) (h : Detection.Hyperbolic M D f)
    (hq : planar Q) (hv : planar V) :
    ¬ (speedLimit f .AB ∧ speedLimit f .AC) := by
  obtain ⟨X,Y,W,T,g⟩ := comparison H h
  exact mt (two_limits g).mp (excludes g (flat_launch H h hq hv))

end Tidal.Passage

end ThreeBody.Space
