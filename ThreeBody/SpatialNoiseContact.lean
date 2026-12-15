module

public import ThreeBody.SpatialNoiseNumbers

/-! # Exact physical collisions with a perturbed input -/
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
/-- The nominal draw k leads to an actual finite-time B–C collision. -/
def collision (u v : ℝ → ℝ) : Set ℝ :=
  {k ∈ rightInterval | ∃ D f, MaximalFlight mass initial (Tilt.velocity (u k) (v k)) D f ∧
     ∃ t ∈ D, 0 ≤ t ∧ lengthAt f t = 0}

lemma contact_iff (hk : k ∈ rightInterval) (hq : 1 ≤ u k) (hv : |v k| ≤ 1/100) :
    k ∈ collision u v ↔ ∃ n, v k = (Curve.constant hq).contact n := by
  let g := Curve.constant hq
  constructor
  · rintro ⟨_,D,f,h,t,_,ht,hz⟩
    obtain ⟨τ,hτ⟩ := applies g hv h
    obtain ⟨n,_,he⟩ := (pass_zero hτ ht).mp hz
    exact ⟨n,he⟩
  rintro ⟨n,he⟩
  obtain ⟨D,f,τ,h⟩ := Steps.realize g hv
  have ht : 0 ≤ τ n := le_trans (by positivity) (h.dates n).1
  exact ⟨hk,D,f,h.launch,τ n,(h.motion _ ht).1,ht,(pass_zero h ht).mpr ⟨n,rfl,he⟩⟩

lemma contact_reading (hk : k ∈ rightInterval) (hq : 1 ≤ u k) (hv : |v k| ≤ 1/100) :
    k ∈ collision u v ↔ ∃ n, gapAt n (u k,v k) = 0 := by
  let g := Curve.constant hq
  obtain ⟨G⟩ := g.pull hv
  rw [contact_iff hk hq hv]
  apply exists_congr
  intro n
  have he := g.pass G n
  have ha : gapAt n (u k,v k) = lengthAt G.f (G.date n) := by
    change gapAt n (u k,v k) = (Depth.Pass.atIndex n).distance G
    rw [(Depth.Pass.atIndex n).distance_eq]
    rfl
  rw [ha]
  constructor
  · intro hn
    have hh : v k - g.contact n = 0 := sub_eq_zero.mpr hn
    linarith only [he.1,he.2,congrArg (fun z : ℝ => z^2) hh]
  intro hn
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith only [he.1,hn,sq_nonneg (v k - g.contact n)]))

end Tidal.Shooting.Noise

end ThreeBody.Space
