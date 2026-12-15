module

public import ThreeBody.SpaceFlyoutTuneFrame

/-! # Spin and observation range at the realized physical time -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Arithmetic Burrau
open Tidal.Shooting
open Tidal.Shooting.Tilt (mass initial base normal)
namespace Enclosures
namespace Tune
open Detect (cut cut_in)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {z : ℝ → Phase}
  {p k l e t s r : ℝ} {a : Number} {i j m n b : ℕ} {u : ℚ}
lemma far_shift (x : E) (Q : Triple3) : Far b (shiftBy x Q) ↔ Far b Q := by
  simp [Far,Tidal.Detection.observer,shiftBy,pair,diag,Prod.fst_add,Prod.snd_add]

lemma ticket_shift (x y : E) (Q V : Triple3) :
    Ticket b (shiftBy x Q) (shiftBy y V) u ↔ Ticket b Q V u := by
  simp only [Ticket,far_shift,Tidal.spin,pair_shift]

variable (H : Run mass e z) (x y : E)

include H in
lemma unpacked (s : ℝ) :
    let p := unpack (globe mass e z s)
    let t := stamp (globe mass e z s)
    (Ready b p ↔ Sundman.ordinary (path mass e z x y t) ∧ Far b (path mass e z x y t)) ∧
    (Located b p u → Ticket b (path mass e z x y t) (deriv (path mass e z x y) t) u) := by
  let t := stamp (globe mass e z s)
  have ht := Detect.globe_mem H s
  have hp : pos mass (unpack (globe mass e z s)) = orbit mass e z t := H.globe_positions s
  have ho : Sundman.ordinary (path mass e z x y t) ↔ 0 < vol (unpack (globe mass e z s)) := by
    rw [path,shift_ordinary,←hp,(Detect.globe_valid H s).ordinary]
  constructor
  · rw [ho,Ready,path,far_shift,hp]
  · intro h
    have hv : deriv (path mass e z x y) t = velocity mass e z y t :=
      (H.newton ht (ho.mpr h.1)).1.deriv
    change Ticket b (path mass e z x y t) (deriv (path mass e z x y) t) u
    rw [hv,path,velocity,ticket_shift]
    have hr := h.2
    rw [hp,H.globe_velocities] at hr
    exact hr

include H in
lemma nonnegative (m : ℕ) : 0 ≤ stamp (diskPath mass e z (cut m)) := by
  have hd : 0 ≤ (cut m:ℝ) := by unfold cut;positivity
  have hu := (expanded_strict (width_pos mass e)).monotoneOn
    (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by constructor <;> norm_num)
    (abs_lt.mp (Reading.interior (cut_in m))) hd
  rw [expanded_zero] at hu
  have hh := H.globe_strict.monotone hu
  simp only [H.globe_zero,stamp,pack,mul_zero] at hh
  exact hh

end Tune
end Enclosures

end ThreeBody.Space
