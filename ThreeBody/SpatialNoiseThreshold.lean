module

public import ThreeBody.SpatialNoisePerturb
public import ThreeBody.SpatialWaitWitness

/-! # A sufficient and a necessary distance to a collision velocity -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Noise
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Precise Reduce.Five Moments
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
open Slow.Tube
variable {p q k l r s a b t d ε R : ℝ} {n m i : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
variable {u v : ℝ → ℝ}
/-- Existence of a strict visit anywhere in the infinite future. -/
lemma below_if (hp : 1 ≤ p) (hk : |k| ≤ 1/100)
    (he : |k-(Curve.constant hp).contact n| ≤ r) (hr : 254/1000*r^2 < R) :
    k ∈ close (fun _ => p) R := by
  let g := Curve.constant hp
  obtain ⟨F⟩ := g.pull hk
  have h₀ := (F.date_pos n).le
  refine ⟨hk,F.D,F.f,F.trial.run,F.date n,h₀,(F.duration h₀).1,?_⟩
  have hm := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hm
  exact lt_of_le_of_lt ((g.pass F n).2.trans (mul_le_mul_of_nonneg_left hm (by norm_num))) hr

lemma only_if (hp : 1 ≤ p) (hk : k ∈ close (fun _ => p) R)
    (hR : R ≤ 1) (hr : 0 ≤ r) (hu : R ≤ 246/1000*r^2) :
    ∃ n, |k-(Curve.constant hp).contact n| < r := by
  let g := Curve.constant hp
  obtain ⟨hs,D,f,hf,t,ht,_,hl⟩ := hk
  obtain ⟨G,rfl,rfl⟩ := from_launch g hs hf
  obtain ⟨n,_,he⟩ := Wait.witness G hR ht hl
  refine ⟨n,?_⟩
  by_contra! h
  have hh := pow_le_pow_left₀ hr h 2
  rw [sq_abs] at hh
  linarith only [hh,(g.pass G n).1,hu,he]

end Tidal.Shooting.Noise

end ThreeBody.Space
