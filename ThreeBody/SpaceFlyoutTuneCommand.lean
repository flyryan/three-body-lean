module

public import ThreeBody.SpaceFlyoutTuneIterate

/-! # Computing the launch for a specified limiting angular momentum -/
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

/-- This version erases the real parameter completely. -/
def inverseName (d : Dial) (G : ∃ g, Slice d g) (w : Number) (hw : |w.val| ≤ 499/50000) :
    Number :=
  routine (procedure d w) (by
    obtain ⟨g,H⟩ := G
    obtain ⟨k,hk⟩ := (H.inverse hw).exists
    exact ⟨k,procedure_ok H hk⟩)

/-- The inverse returns a full approximation routine, with a single
specified error for each requested bit depth. -/
def calibrate (d : Dial) (G : Slice d g) (w : Number) (hw : |w.val| ≤ 499/50000) :
    Number :=
  routine (procedure d w) (by
    obtain ⟨k,hk⟩ := (G.inverse hw).exists
    exact ⟨k,procedure_ok G hk⟩)

theorem calibrate_match (G : Slice d g) (hw : |w.val| ≤ 499/50000) :
    Matches g w.val (calibrate d G w hw).val := by
  obtain ⟨k,hk⟩ := (G.inverse hw).exists
  unfold calibrate
  rw [routine_value (procedure_ok G hk)]
  exact hk

theorem solve (G : Slice d g) (hw : |w.val| ≤ 499/50000) :
    Matches g w.val k ↔ k = (calibrate d G w hw).val :=
  ⟨fun hk => G.unique hk (calibrate_match G hw),fun hk => hk.symm ▸ calibrate_match G hw⟩

theorem achieved (G : Slice d g) (hw : |w.val| ≤ 499/50000)
    (H : MaximalFlight mass initial
      (Tilt.velocity (d.set (calibrate d G w hw)).val (calibrate d G w hw).val) D f) :
    (∀ t ≥ 0, t ∈ D) ∧ Tendsto (signed f) atTop (𝓝 w.val) := by
  have h := calibrate_match G hw
  rw [G.action] at H
  have ht : Slow.Trial (g (calibrate d G w hw).val) (calibrate d G w hw).val D f := ⟨H,G.fast _,h.1⟩
  exact ⟨fun _ hu => ht.tail.future hu,
    h.2 ▸ ht.signed_limit⟩

lemma exact_zero : |(known 0).val| ≤ 499/50000 := by rw [Number.val_known];norm_num

def tuned (d : Dial) (G : Slice d g) := calibrate d G (known 0) exact_zero

theorem tuned_iff (G : Slice d g) :
    Slow.selects (g k) k ↔ k = (tuned d G).val := by
  rw [tuned,←solve G exact_zero,Matches,Number.val_known,Rat.cast_zero]
  constructor
  · intro h
    exact ⟨h.small.le,h.target_eq⟩
  rintro ⟨hk,hh⟩
  have hb := G.shift hk
  rw [hh,zero_sub,abs_neg] at hb
  exact (Slow.selected (G.fast _) (lt_of_le_of_lt hb (by norm_num))).mpr hh

theorem tuned_ok (G : Slice d g) :
    Slow.selects (d.set (tuned d G)).val (tuned d G).val := by
  rw [G.action]
  exact (tuned_iff G).mpr rfl

end Tune
end Enclosures

end ThreeBody.Space
