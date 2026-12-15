module

public import ThreeBody.SpaceFlyoutPeriRound
public import ThreeBody.SpaceFlyoutWaveRun
public import ThreeBody.SpaceFlyoutTuneWarm

/-! # Rational speed and energy requests with the physical units retained -/
@[expose] public section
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
open Search (noise)
open Wave.Numerical Enclosures
namespace Demand
variable {w : Query}

noncomputable def schedule : Query → ℝ → ℝ
  | .speed p => fun _ => p
  | .energy e => Tilt.adjust e

def asks (w : Query) (p k : ℝ) : Prop := match w with
  | .speed y => p = y
  | .energy e => mass.energyOf initial (Tilt.velocity p k) = e

def Certified (w : Query) (b : ℕ) (i : ℤ) : Prop :=
  ∀ k : ℝ, Band b i k → asks w (schedule w k) k ∧
    Guaranteed (schedule w k) k (noise b:ℝ)

theorem curve (hw : w.valid = true) : Curve (schedule w) := by
  cases w <;> simp only [schedule]
  · apply Curve.constant
    simpa using (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true hw)
  · apply Curve.level
    simpa using (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true hw)

theorem respects (hw : w.valid = true) (hk : |k| ≤ 1/100) :
    asks w (schedule w k) k := by
  cases w with
  | speed p => rfl
  | energy e =>
    simp only [asks,schedule]
    exact Tune.energy (by simpa using (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true hw)) hk

theorem fits (hw : w.valid = true) :
    w.Fits (schedule w (curve hw).tuned) (curve hw).tuned :=
  ⟨(curve hw).aims,respects hw (curve hw).result.1⟩

theorem of_close {z : ℚ} (hw : w.valid = true) (hb : 8 ≤ b)
    (hz : |(curve hw).tuned-(z:ℝ)| ≤ (noise (b+8):ℝ)) :
    Certified w b (numerator b z) := by
  intro k hk
  have hG := Band.precision (curve hw) hb hz hk
  exact ⟨respects hw hG.small,hG⟩

def dial : (w : Query) → w.valid = true → Tune.Dial
  | .speed p, hp => Tune.fixed (known p) (by
      rw [Number.val_known]
      exact_mod_cast of_decide_eq_true hp)
  | .energy e, _ => Tune.level (known e)

theorem dial_ok (hw : w.valid = true) : Tune.Slice (dial w hw) (schedule w) := by
  cases w with
  | speed p =>
    have hv : 1 ≤ (known p).val := by
      rw [Number.val_known]; simpa using (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true hw)
    have H₀ := Tune.fixed_ok hv
    simpa only [dial,schedule,Number.val_known] using H₀
  | energy e =>
    have hv : -(2/3) ≤ (known e).val := by
      rw [Number.val_known]; simpa using (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true hw)
    have H₀ := Tune.level_ok hv
    simpa only [dial,schedule,Number.val_known] using H₀

end Demand

end Tidal.Shooting.Depth

end ThreeBody.Space
