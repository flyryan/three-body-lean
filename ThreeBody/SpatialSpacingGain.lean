module

public import ThreeBody.SpatialSpacingVector

/-! # The signed angular momentum gain on the collision-free limiting trajectory -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

open Average (coefficient)
open BoundedPair (turn)
variable {W d : E} {F : Sweep p k} {e θ P L : ℝ}

lemma axis_limit {ι : Type} {l : Filter ι} {z : ι → E} {x : E} (h : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => z i 2) l (𝓝 (x 2)) :=
  ((show Continuous (fun u : E => u 2) by fun_prop).tendsto x).comp h

theorem orientation (H : Curve φ) (F : Sweep (φ H.tuned) H.tuned)
    (hr : Average.Realization (φ H.tuned) H.tuned e F.D F.f L)
    (m : Average.Match (φ H.tuned) F.f e l θ W d) :
    coefficient mass (2/l^2) W d 2 = -(2*√L) := by
  have hs := (axis_limit m.law.spin).comp F.increasing_time
  have hh := (H.momentum F hr).neg
  exact tendsto_nhds_unique hs (hh.congr fun n => by
    rw [mul_neg,neg_neg]
    rfl)

theorem torque_gain (H : Curve φ) (F : Sweep (φ H.tuned) H.tuned)
    (hr : Average.Realization (φ H.tuned) H.tuned e F.D F.f L)
    (m : Average.Match (φ H.tuned) F.f e l θ W d) :
    let P := 2*π/(l^3/2)
    Tendsto (fun n => F.date n^3*swing F n) atTop (𝓝 (P*(4*√L))) := by
  intro P
  have hh := axis_limit (vector_increment (H.chosen F) m)
  have he : P*(4*√L) =
      (P • ((-(2:ℝ)) • coefficient mass (2/l^2) W d)) (2:Fin 3) := by
    change _ = P * (-2 * coefficient mass (2/l^2) W d 2)
    rw [orientation H F hr m]
    ring
  rw [he]
  exact hh

theorem scaled_gain (H : Curve φ) (F : Sweep (φ H.tuned) H.tuned)
    (hr : Average.Realization (φ H.tuned) H.tuned e F.D F.f L)
    (m : Average.Match (φ H.tuned) F.f e l θ W d) :
    let P := 2*π/(l^3/2)
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^3*swing F n) atTop (𝓝 (4*√L/P^2)) := by
  intro P
  have hp : 0 < P := by have := m.root;unfold P;positivity
  obtain ⟨phase,T,C,g⟩ := m.phases
  have hh := (torque_gain H F hr m).div ((F.period g).pow 3) (by positivity)
  rw [show 4*√L/P^2 = P*(4*√L)/P^3 by field_simp]
  refine hh.congr fun n => ?_
  have ht := F.date_pos n
  have hx : 0 < (n:ℝ)+1 := by positivity
  simp only [Pi.div_apply]
  field_simp

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
