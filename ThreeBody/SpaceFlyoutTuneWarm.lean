module

public import ThreeBody.SpaceFlyoutTuneSeed

/-! # An executable 31-bit starting estimate for the correction sequence -/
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

def refineFrom (d : Dial) (q : ℚ) : ℕ → ℚ
  | 0 => q
  | i+1 => improve d (known 0) (31+7*i) (refineFrom d q i)

def warm (d : Dial) (q : ℚ) (b : ℕ) : ℚ := refineFrom d q ((b+6-31)/7)

lemma refine_ok (G : Slice d g) (h : Slow.selects (g k) k) {q : ℚ}
    (hq : |k - (q:ℝ)| ≤ (Search.noise 31:ℝ)) (i : ℕ) :
    |(refineFrom d q i:ℝ) - k| ≤ (Search.noise (31+7*i):ℝ) := by
  have hh : Matches g (known 0).val k := by
    rw [Matches,Number.val_known,Rat.cast_zero]
    exact ⟨h.small.le,h.target_eq⟩
  induction i with
  | zero => rw [refineFrom,abs_sub_comm];exact hq
  | succ i ih =>
    rw [refineFrom,show 31+7*(i+1) = 31+7*i+7 by omega]
    exact improve_ok G hh ih

theorem warm_ok (G : Slice d g) (h : Slow.selects (g k) k) {q : ℚ}
    (hq : |k - (q:ℝ)| ≤ (Search.noise 31:ℝ)) : Approximates (warm d q) k := by
  intro n
  rw [abs_sub_comm]
  apply (refine_ok G h hq ((n+6-31)/7)).trans
  apply Search.noise_decreases
  omega

def initialSpeed (a : Number) (ha : 1 ≤ a.val) :=
  warm (fixed a ha) (seed a ha)

def initialEnergy (a : Number) := warm (level a) (seedEnergy a)

theorem initialSpeed_ok (ha : 1 ≤ a.val) (hu : a.val ≤ 31) :
    Approximates (initialSpeed a ha) (tunedSpeed a ha).val :=
  warm_ok (fixed_ok ha) ((speed_iff ha).mpr rfl) (seed_speed ha hu)

theorem initialEnergy_ok (he : -(2/3) ≤ a.val) (hu : (zeroSpeed a).val ≤ 31) :
    Approximates (initialEnergy a) (tunedEnergy a he).2.val := by
  have hh := (energy_ready he).1
  rw [show (tunedEnergy a he).1.val = Tilt.adjust a.val (tunedEnergy a he).2.val from
    drive_eq a _] at hh
  exact warm_ok (level_ok he) hh (seed_level he hu)

lemma moderate_level (he : a.val ≤ 319) : (zeroSpeed a).val ≤ 31 := by
  have hb : Tilt.external ≤ 1/249 := by
    have hu : 498 ≤ Tidal.Ejection.separation initial :=
      (by
        obtain ⟨k,D,f,h⟩ := Tilt.fixed_speed le_rfl
        simpa only [h.run.position] using h.separation (le_refl 0))
    obtain ⟨ha,hb⟩ := le_min_iff.mp hu
    exact (add_le_add (one_div_le_one_div_of_le (by norm_num) ha)
      (one_div_le_one_div_of_le (by norm_num) hb)).trans (by norm_num)
  rw [zeroSpeed,drive_eq,Tilt.adjust,max_le_iff,Number.val_known,Rat.cast_zero]
  exact ⟨by norm_num,Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hb,he]⟩⟩

theorem at_moderate_energy (he : -(2/3) ≤ a.val) (hu : a.val ≤ 319) :
    Approximates (initialEnergy a) (tunedEnergy a he).2.val :=
  initialEnergy_ok he (moderate_level hu)

end Tune
end Enclosures

end ThreeBody.Space
