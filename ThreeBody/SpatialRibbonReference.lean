module

public import ThreeBody.SpaceNewtonSecRefineReference
public import ThreeBody.SpatialRibbonExact

/-! # Connecting each new physical integration to the inverse estimate -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover
open Sec.Refine
namespace Calibrate

variable {a b ρ : ℝ} {u v : Index → ℝ} {p : ℚ} {f g : Index → ℚ}
  {s : Finset Index} {mode : Mode} {k N : ℕ}

/-- The time, required precision, and initial multiplier are parameters
of the test. They are never read back from a list of claimed outputs. -/
structure Sample where
  reports : List Report
  cuts : Fin (reports.length+1) → ℚ
  panels : List Panel

def Sample.accept (q : Sample) (p : ℚ) (k : ℕ) : Bool :=
  ready k q.reports &&
    (Scan.accept (Enclosures.TestFlight.problem p) 12 (1/128) (1/2^k) (1/2^k)
      q.reports q.cuts q.panels).isSome

def Sample.read (q : Sample) : Index → ℚ := Sec.Refine.value q.reports

def Actual (l : ℝ) (v : Index → ℝ) : Prop :=
  Measurements Seven.masses Seven.initial 0 l v

lemma true_settings : Fixed inputRadius Seven.masses Seven.initial 0 :=
  Fixed.exact radius_spec.1

theorem actual_values (ok : certified ws = true) (ha : |a| ≤ 2) :
    ∃! v, Actual a v := true_settings.unique_measurements ok ha

lemma signaled (ok : certified ws = true) (ha : |a| ≤ 2) (hu : Actual a u) :
    Row Seven.masses Seven.initial 0 a u :=
  Measurements.record hu true_settings (by positivity : 0 < (2:ℕ)^256) radius_spec.2
    (Bool.and_eq_true_iff.mp (proved (ordinary ok))).1 ha

/-- Transfer the finite, accepted scalar check to the actual fourteen readings
of the prescribed physical trajectory. -/
theorem Sample.close {q : Sample} (ok : certified ws = true) (hp : |(p:ℝ)| ≤ 2)
    (hu : Actual (p:ℝ) u) (hq : q.accept p k = true) (i : Index) :
    |(q.read i:ℝ)-u i| ≤ bit k := by
  obtain ⟨hw,he⟩ := Bool.and_eq_true_iff.mp hq
  obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨D,F,τ,H,_,ht,rfl⟩ := signaled ok hp hu
  have hm : 0 < (2:ℕ)^256 := by positivity
  have hn := true_settings.constants.near radius_spec.2
  have ha := true_settings.shared hm p p
  obtain ⟨_,_,ξ,hξ⟩ := physical (b₁ := seed _ inputRadius)
    (C := settings _ inputRadius) Family.reference hn H (half_unit hp) ha.place ha.speed
    (Bool.and_eq_true_iff.mp (proved (ordinary ok))).1
  have ht' : Listing (units (2^256)) F ((p:ℝ)/2) 0 12 (targets (2^256)) ξ := by
    simpa only [settings,Rat.cast_ofNat] using hξ
  rw [←same_readings hm (half_unit hp) ht' ht]
  rw [zero_add] at H
  exact reference_ok hw hB H ht' (count _) i

end Calibrate

end ThreeBody.Space.Newton.Ribbon.SevenRun
