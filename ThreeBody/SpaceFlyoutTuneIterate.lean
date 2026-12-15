module

public import ThreeBody.SpaceFlyoutTuneRound

/-! # Seven more certified bits per spin evaluation -/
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
variable {d : Dial} {g : ℝ → ℝ} {w : Number} {c : Number}

def short (w : Number) := approx w.data w.readable

lemma short_ok (w : Number) : Approximates (short w) w.val :=
  number_approximations w

/-- Compute a correction inside the allowed velocity interval. -/
def improve (d : Dial) (w : Number) (b : ℕ) (u : ℚ) : ℚ :=
  let c := known (clip u)
  let j := estimate (d.set c) c (d.fast c)
    (by simp only [c,Number.val_known];exact clip_range u) (b+11)
  clip (clip u - j + short w (b+11))

theorem improve_ok (G : Slice d g) (h : Matches g w.val k)
    (he : |(u:ℝ)-k| ≤ (Search.noise b:ℝ)) :
    |(improve d w b u:ℝ)-k| ≤ (Search.noise (b+7):ℝ) := by
  have hm : |(known (clip u)).val| ≤ 1/100 := by rw [Number.val_known];exact clip_range u
  have hj := estimate_ok (d.fast (known (clip u))) hm (b+11)
  rw [G.action,Number.val_known] at hj
  exact step_error G h (clip_range u) ((clip_bound h.1 u).trans he) hj (short_ok w _)

/-- Step zero needs only the requested limiting spin. -/
def iterate (d : Dial) (w : Number) : ℕ → ℚ
  | 0 => clip (short w 17)
  | n+1 => improve d w (15+7*n) (iterate d w n)

theorem iterate_ok (G : Slice d g) (h : Matches g w.val k) (i : ℕ) :
    |(iterate d w i:ℝ)-k| ≤ (Search.noise (15+7*i):ℝ) := by
  induction i with
  | zero =>
    rw [iterate]
    apply (clip_bound h.1 _).trans
    have hh := G.shift h.1
    rw [h.2] at hh
    have hw := short_ok w 17
    rw [abs_sub_comm] at hw
    apply (abs_sub_le _ w.val _).trans ((add_le_add hw hh).trans _)
    norm_num [Search.noise]
  | succ i ih =>
    rw [iterate,show 15+7*(i+1) = 15+7*i+7 by omega]
    exact improve_ok G h ih

def cycles (b : ℕ) := (b + 6 - 15) / 7

def procedure (d : Dial) (w : Number) (b : ℕ) := iterate d w (cycles b)

theorem procedure_ok (G : Slice d g) (h : Matches g w.val k) :
    Approximates (procedure d w) k := by
  intro b
  rw [abs_sub_comm]
  apply (iterate_ok G h (cycles b)).trans
  apply Search.noise_decreases
  unfold cycles
  omega

end Tune
end Enclosures

end ThreeBody.Space
