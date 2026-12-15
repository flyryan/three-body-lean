module

public import ThreeBody.WaveFiveCenters

/-! # Distance bounds under simultaneous errors in both input velocities -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Reduce.Five
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
variable {p q k l r t : ℝ} {n : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
open Moments
variable {m i : ℕ}

/-- The input errors are independent. Only the resulting speed
has to stay in the certified speed interval. -/
lemma displacement (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : |q-p| ≤ 3/10^17)
    (he : |l-k| ≤ 1/10^18) (i : ℕ) :
    |(l-(Curve.constant hq).contact i)-(k-(Curve.constant hp).contact i)| ≤ 108/10^20 := by
  have ha := contact_speed hq hp i
  have hb := abs_le.mp (show |(Curve.constant hq).contact i-(Curve.constant hp).contact i|
      ≤ 8/10^20 by linarith only [ha,hs])
  rw [abs_le] at he ⊢
  constructor <;> linarith

lemma far_lower (hp : 1 ≤ p) (h : Levels (Curve.constant hp) low highK m n)
    (hk : k ∈ farSet (Curve.constant hp) m)
    (hq : 1 ≤ q) (hs : |q-p| ≤ 3/10^17) (he : |l-k| ≤ 1/10^18)
    (hf : Forecast (Curve.constant hq) l D f) :
    1/10^34 < minimum f := by
  obtain ⟨t,ht⟩ := hf.attained
  obtain ⟨τ,hh,_,hi⟩ := hf.passes
  obtain ⟨i,hi,_,_⟩ := hi _ ht
  have ha := far_away h hk i
  have hb := abs_sub_abs_le_abs_sub (k-(Curve.constant hp).contact i) (l-(Curve.constant hq).contact i)
  rw [abs_sub_comm (k-_)] at hb
  have hd : 202/10^19 ≤ |l-(Curve.constant hq).contact i| := by
    linarith only [ha,hb,displacement hp hq hs he i]
  have hw := pow_le_pow_left₀ (by norm_num) hd 2
  rw [sq_abs] at hw
  rw [←ht.2,hi]
  linarith only [hw,(hh.depths i).1]

lemma near_upper (hp : 1 ≤ p) (hk : k ∈ nearSet (Curve.constant hp) m)
    (hq : 1 ≤ q) (hs : |q-p| ≤ 3/10^17) (he : |l-k| ≤ 1/10^18)
    (hf : Forecast (Curve.constant hq) l D f) :
    minimum f < 1/10^34 := by
  obtain ⟨i,_,_,hi⟩ := (window_iff _ (m+1) 19).mp hk
  have hb := abs_sub_abs_le_abs_sub (l-(Curve.constant hq).contact i) (k-(Curve.constant hp).contact i)
  have hd : |l-(Curve.constant hq).contact i| ≤ 198/10^19 := by
    linarith only [hi,hb,displacement hp hq hs he i]
  have hw := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hw
  obtain ⟨τ,hh,_,_⟩ := hf.passes
  have ht := (hh.dates i).1
  have hn : (0:ℝ) ≤ i := Nat.cast_nonneg _
  refine lt_of_le_of_lt (le_time _ (show 0 ≤ τ i by linarith only [ht,hn])) ?_
  linarith only [hw,(hh.depths i).2]

end Tidal.Shooting.Reduce.Five

end ThreeBody.Space
