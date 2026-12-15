module

public import ThreeBody.SpaceFlyoutPeriEnergy
public import ThreeBody.SpatialTuneLaunch

/-! # One distance measurement at an indexed minimum or in the limit -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
/-- The final measurement refers to the limit along the sequence of minima.
It is not the minimum over all future time. -/
inductive Pass
  | atIndex (n : ℕ)
  | final
  deriving Inhabited,DecidableEq

variable {F : Sweep p k} {G : Sweep q l}

lemma thermal_compare (F : Sweep p k) (G : Sweep q l) (n : ℕ)
    (hk : |k-l| ≤ δ) (hp : |p-q| ≤ 3*δ) :
    |thermal F n-thermal G n| ≤ δ/50 := by
  have ht : Tendsto (fun u : ℝ => u) (𝓝[>] δ) (𝓝 δ) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto (ht.div_const 50)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hd : δ < z := hz
  have hh := ((abs_nonneg _).trans hk).trans_lt hd
  have he : |p-q| ≤ 3*z := by linarith only [hp,hd]
  rcases le_total q p with h|h
  · exact thermal_delta (Sweep.match_pair F G h hh (hk.trans hd.le) he) n
  rw [abs_sub_comm]
  exact thermal_delta (Sweep.match_pair G F h hh ((abs_sub_comm l k).trans_le (hk.trans hd.le))
    ((abs_sub_comm q p).trans_le he)) n

namespace Pass

def heat : Pass → Sweep p k → ℝ
  | .atIndex n, F => thermal F n
  | .final, F => atTop.limUnder (thermal F)

def spin : Pass → ℝ → ℝ → ℝ
  | .atIndex n, p, k => Slow.measure n p k
  | .final, p, k => target p k

def distance : Pass → Sweep p k → ℝ
  | .atIndex n, F => lengthAt F.f (F.date n)
  | .final, F => liminf (lengthAt F.f) atTop

lemma final_heat (F : Sweep p k) :
    Tendsto (thermal F) atTop (𝓝 (heat .final F)) ∧
      Peri (heat .final F) (target p k) (distance .final F) := by
  obtain ⟨_,_,h,he,hp⟩ := F.minima_law
  have ht : Tendsto (thermal F) atTop (𝓝 h) := he.comp F.increasing_time
  rw [heat,ht.limUnder_eq]
  exact ⟨ht,hp⟩

lemma peri (i : Pass) (F : Sweep p k) :
    Peri (i.heat F) (i.spin p k) (i.distance F) := by
  cases i with
  | atIndex n =>
    rw [spin,F.measure_eq]
    exact F.peri n
  | final => exact (final_heat F).2

lemma compare (i : Pass) (F : Sweep p k) (G : Sweep q l) (hk : |k-l| ≤ δ)
    (hp : |p-q| ≤ 3*δ) : |i.heat F-i.heat G| ≤ δ/50 := by
  cases i with
  | atIndex n => exact thermal_compare F G n hk hp
  | final =>
    exact le_of_tendsto (((final_heat F).1.sub (final_heat G).1).abs)
      (Eventually.of_forall fun n => thermal_compare F G n hk hp)

lemma response (i : Pass) (hφ : Curve φ) : Response (fun k => i.spin (φ k) k) := by
  cases i with
  | atIndex n => exact hφ.finite n
  | final => exact hφ.limit

end Pass

end Tidal.Shooting.Depth

end ThreeBody.Space
