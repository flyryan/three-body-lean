module

public import ThreeBody.SpatialBurrauLedger
public import ThreeBody.SpacePlanarOrbit
import BurrauProof.Block0000
import BurrauProof.Block0048
import BurrauProof.Block0096
import BurrauProof.Block0144
import BurrauProof.Block0192
import BurrauProof.Block0240
import BurrauProof.Block0288
import BurrauProof.Block0336
import BurrauProof.Block0384
import BurrauProof.Block0432
import BurrauProof.Block0480
import BurrauProof.Block0528
import BurrauProof.Block0576
import BurrauProof.Block0624
import BurrauProof.Block0672
import BurrauProof.Block0720
import BurrauProof.Block0768
import BurrauProof.Block0816
import BurrauProof.Block0864
import BurrauProof.Block0912
import BurrauProof.Block0960
import BurrauProof.Block1008
import BurrauProof.Block1056
import BurrauProof.Block1104
import BurrauProof.Block1152
import BurrauProof.Block1200
import BurrauProof.Block1248
import BurrauProof.Block1296
import BurrauProof.Block1344
import BurrauProof.Block1392
import BurrauProof.Block1440
import BurrauProof.Block1488
import BurrauProof.Block1536
import BurrauProof.Block1584
import BurrauProof.Block1632
import BurrauProof.Block1680
import BurrauProof.Block1728
import BurrauProof.Block1776
import BurrauProof.Block1824
import BurrauProof.Block1872
import BurrauProof.Block1920
import BurrauProof.Block1968
import BurrauProof.Block2016
import BurrauProof.Block2064
import BurrauProof.Block2112
import BurrauProof.Block2160
import BurrauProof.Block2208
import BurrauProof.Block2256
import BurrauProof.Block2304
import BurrauProof.Block2352
import BurrauProof.Block2400
import BurrauProof.Block2448
import BurrauProof.Block2496
import BurrauProof.Block2544
import BurrauProof.Block2592
import BurrauProof.Block2640
import BurrauProof.Block2688
import BurrauProof.Block2736
import BurrauProof.Block2784
import BurrauProof.Block2832
import BurrauProof.Block2880
import BurrauProof.Block2928
import BurrauProof.Block2976
import BurrauProof.Block3024
import BurrauProof.Block3072
import BurrauProof.Block3120
import BurrauProof.Block3168
import BurrauProof.Block3216
import BurrauProof.Block3264
import BurrauProof.Block3312
import BurrauProof.Block3360
import BurrauProof.Block3408
import BurrauProof.Block3456
import BurrauProof.Block3504
import BurrauProof.Block3552
import BurrauProof.Block3600
import BurrauProof.Block3648
import BurrauProof.Block3696
import BurrauProof.Block3744
import BurrauProof.Block3792
import BurrauProof.Block3840
import BurrauProof.Block3888

/-! # Closed kernel proof from the at-rest triangle and its starting box. -/
@[expose] public section
noncomputable section
open Set Filter
namespace ThreeBody.Space.Newton.Radix

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem checked : Ledger release Burrau.terminal :=
  (.join (.join (.join (.join (.join (.join part0000 part0048) (.join part0096 (.join part0144 part0192))) (.join (.join part0240 part0288) (.join part0336 (.join part0384 part0432)))) (.join (.join (.join part0480 part0528) (.join part0576 (.join part0624 part0672))) (.join (.join part0720 part0768) (.join part0816 (.join part0864 part0912))))) (.join (.join (.join (.join part0960 part1008) (.join part1056 (.join part1104 part1152))) (.join (.join part1200 part1248) (.join part1296 (.join part1344 part1392)))) (.join (.join (.join part1440 part1488) (.join part1536 (.join part1584 part1632))) (.join (.join part1680 (.join part1728 part1776)) (.join part1824 (.join part1872 part1920)))))) (.join (.join (.join (.join (.join part1968 part2016) (.join part2064 (.join part2112 part2160))) (.join (.join part2208 part2256) (.join part2304 (.join part2352 part2400)))) (.join (.join (.join part2448 part2496) (.join part2544 (.join part2592 part2640))) (.join (.join part2688 part2736) (.join part2784 (.join part2832 part2880))))) (.join (.join (.join (.join part2928 part2976) (.join part3024 (.join part3072 part3120))) (.join (.join part3168 part3216) (.join part3264 (.join part3312 part3360)))) (.join (.join (.join part3408 part3456) (.join part3504 (.join part3552 part3600))) (.join (.join part3648 (.join part3696 part3744)) (.join part3792 (.join part3840 part3888)))))))

variable {D : Set ℝ} {F : ℝ → Triple3} {Q V : Triple3}

theorem wide (H : MaximalFlight Seven.masses Q V D F) (hb : At release D F) :
    (∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Apart (F t) (1/2500)) ∧
    Burrau.Exit (F 72) (deriv F 72) :=
  checked.wide H hb

theorem from_box (H : MaximalFlight Seven.masses Q V D F) (hb : At Burrau.launch D F) :
    (∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Apart (F t) (1/2500)) ∧
    Burrau.Exit (F 72) (deriv F 72) :=
  checked.from_box H hb

theorem exact (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 0) D F) :
    (∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Apart (F t) (1/2500)) ∧
    Burrau.Exit (F 72) (deriv F 72) :=
  checked.exact H

open ThreeBody.Space.Burrau (Permanent)

/-- Exact Pythagorean triangle, released from rest. -/
theorem forever : ∃! F : ℝ → Triple3, Permanent Seven.initial 0 F :=
  checked.forever

/-- Simultaneous coordinate errors for both position and velocity in 3D. -/
theorem spatial
    (hp : Family.Box9 (1/2^1200) Q Seven.initial)
    (hv : Family.Box9 (1/2^1200) V 0) :
    ∃! F : ℝ → Triple3, Permanent Q V F :=
  checked.spatial hp hv

/-- Every portion of the same limiting ellipse is approached arbitrarily late. -/
theorem ellipse :
    ∃! F, Permanent Seven.initial 0 F ∧ ∃ A B, ThreeBody.Space.Burrau.Follows F 72 A B :=
  checked.ellipse

theorem ellipse_spatial
    (hp : Family.Box9 (1/2^1200) Q Seven.initial)
    (hv : Family.Box9 (1/2^1200) V 0) :
    ∃! F, Permanent Q V F ∧ ∃ A B, ThreeBody.Space.Burrau.Follows F 72 A B :=
  checked.ellipse_spatial hp hv

/-- The exact initial data, Newton's equations, all three distance bounds,
boundedness of the inner pair and escape of mass 3. No numerical premise. -/
theorem pythagorean :
    ∃! F : ℝ → Triple3, F 0 = Seven.initial ∧ deriv F 0 = 0 ∧
      (∀ t, HasDerivAt F (deriv F t) t ∧
        HasDerivAt (deriv F) (Seven.masses.accel (F t)) t) ∧
      (∀ t, 1/2500 ≤ ‖(F t).2.1-(F t).1‖ ∧
        1/2500 ≤ ‖(F t).2.2-(F t).2.1‖ ∧ 1/2500 ≤ ‖(F t).2.2-(F t).1‖) ∧
      (∃ K : ℝ, ∀ t, ‖(F t).2.2-(F t).2.1‖ ≤ K) ∧
      Tendsto (fun t => ‖(F t).2.1-(F t).1‖) atTop atTop ∧
      Tendsto (fun t => ‖(F t).2.2-(F t).1‖) atTop atTop ∧
      Tendsto (fun t => ‖(F t).1-(1/9:ℝ) • ((4:ℝ) • (F t).2.1+(5:ℝ) • (F t).2.2)‖)
        atTop atTop :=
  checked.pythagorean

end ThreeBody.Space.Newton.Radix

open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Burrau

/-- A formulation entirely in ordinary two-dimensional coordinates. -/
theorem burrau_plane :
    ∃! g : ℝ → Planar.State,
      Planar.Newtonian g univ ∧
      (∀ t, g (-t) = g t) ∧
      (∀ t, 1/2500 ≤ ‖(g t).2.1-(g t).1‖ ∧ 1/2500 ≤ ‖(g t).2.2-(g t).2.1‖ ∧
        1/2500 ≤ ‖(g t).2.2-(g t).1‖) ∧
      (∃ K : ℝ, ∀ t, ‖(g t).2.2-(g t).2.1‖ ≤ K) ∧
      Tendsto (fun t => ‖(g t).1-(1/9:ℝ) • ((4:ℝ) • (g t).2.1+(5:ℝ) • (g t).2.2)‖)
        atTop atTop ∧
      Tendsto (fun t => Planar.distance (g t)) atBot atTop ∧
      (∀ t : ℝ, 72 ≤ |t| → 1/648 < Planar.radius (g t) ∧ Planar.radius (g t) < 2 ∧
        32+3/2*(|t|-72) ≤ Planar.distance (g t)) ∧
      ∀ (D : Set ℝ) (w : ℝ → Planar.State), IsOpen D → IsPreconnected D → 0 ∈ D →
        Planar.Newtonian w D → EqOn w g D :=
  Planar.orbit Newton.Radix.forever

/-- A single nondegenerate limiting relative ellipse for each admitted
three-dimensional initial condition. -/
theorem burrau_ellipse {Q V : Triple3}
    (hp : Newton.Family.Box9 (1/2^1200) Q Seven.initial)
    (hv : Newton.Family.Box9 (1/2^1200) V 0) :
    ∃! f, Permanent Q V f ∧ ∃ A B, Burrau.Follows f 72 A B ∧ revisited f = locus A B := by
  obtain ⟨f,hf,hu⟩ := Newton.Radix.ellipse_spatial hp hv
  obtain ⟨A,B,h⟩ := hf.2
  refine ⟨f,⟨hf.1,A,B,h,h.exactly⟩,?_⟩
  rintro g ⟨hg,C,D,h',_⟩
  exact hu g ⟨hg,C,D,h'⟩

end ThreeBody.Space
