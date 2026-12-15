module

public import ThreeBody.SpaceFlyoutTuneRead

/-! # Adjustable exterior speed at a fixed energy or on a Lipschitz section -/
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
/-- The executable speed controller acts on names. -/
structure Dial where
  set : Number → Number
  fast : ∀ a, 1 ≤ (set a).val

/-- Constraints on the real function implemented by a controller. -/
structure Slice (d : Dial) (g : ℝ → ℝ) : Prop where
  fast : ∀ u : ℝ, 1 ≤ g u
  action : ∀ c, (d.set c).val = g c.val
  lip : ∀ {x y}, |x| ≤ 1/100 → |y| ≤ 1/100 → |g x-g y| ≤ 3 * |x-y|

def fixed (a : Number) (ha : 1 ≤ a.val) : Dial := ⟨fun _ => a,fun _ => ha⟩

theorem fixed_ok (ha : 1 ≤ a.val) : Slice (fixed a ha) (fun _ => a.val) where
  fast _ := ha
  action _ := rfl
  lip := by intro x y _ _;rw [sub_self,abs_zero];positivity

/-- The zero-exterior-velocity energy is computed from the original
positions. There is no separate constant for the initial potential. -/
def drive (a c : Number) :=
  let zero := unit.energy X (speed (known 0) c) valid
  (known 1).bigger ((known 3).times (a.minus zero)).root

lemma drive_eq (a c : Number) : (drive a c).val = Tilt.adjust a.val c.val := by
  unfold drive
  rw [Number.val_bigger,Number.val_root,Number.val_times,Number.val_minus,System.val_energy,
    system_eq,x_eq,speed_eq,Tilt.energy,Tilt.adjust]
  simp only [Number.val_known,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat]
  congr 3
  ring

def level (a : Number) : Dial :=
  ⟨drive a, fun c => by rw [drive_eq,Tilt.adjust];exact le_max_left _ _⟩

lemma energy (he : -(2/3) ≤ e) (hk : |k| ≤ 1/100) :
    mass.energyOf initial (Tilt.velocity (Tilt.adjust e k) k) = e := by
  have hh : 1 ≤ 3*(e+1+Tilt.external-k^2/4) := by
    nlinarith only [he,Tilt.launch_cost,sq_le_sq' (abs_le.mp hk).1 (abs_le.mp hk).2]
  have hs := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_one] at hs
  rw [Tilt.energy,Tilt.adjust,max_eq_right hs,Real.sq_sqrt (zero_le_one.trans hh)]
  ring

theorem level_ok (he : -(2/3) ≤ a.val) : Slice (level a) (Tilt.adjust a.val) where
  fast _ := le_max_left _ _
  action := drive_eq a
  lip hx hy := Slow.same_energy_slice (le_max_left _ _) (le_max_left _ _) hx hy
    ((energy he hx).trans (energy he hy).symm)

end Tune
end Enclosures

end ThreeBody.Space
