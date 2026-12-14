module

public import ThreeBody.SpatialRibbonSecants

/-! # Exact identification by any two physical measurements -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover
variable {W : Triple3} {a b : ℝ} {u v f : Index → ℝ} {ρ σ : ℝ}

/-- Ask both physical checks to accept the very same list of pieces. -/
def certified (ws : List Piece) :=
  tested ws && varied (2^256) inputRadius (1/10^14) ws

lemma ordinary (ok : certified ws = true) : tested ws = true :=
  (Bool.and_eq_true_iff.mp ok).1

theorem Measurements.sensitive (hu : Measurements M Q W a u) (hv : Measurements M Q W b v)
    (h : Fixed inputRadius M Q W) (ok : certified ws = true)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    Sec.Controls (1/10^14) (a/2) (b/2) u v :=
  hu.controls hv h (by positivity : 0 < (2:ℕ)^256) radius_spec.2
    (Bool.and_eq_true_iff.mp (proved (ordinary ok))).1 (Bool.and_eq_true_iff.mp ok).2 ha hb

theorem Measurements.close (hu : Measurements M Q W a u) (hv : Measurements M Q W b v)
    (h : Fixed inputRadius M Q W) (ok : certified ws = true)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (i : Index) :
    |u i - v i| ≤ |a-b|/9600 := by
  have H := (hu.sensitive hv h ok ha hb).upper (half_unit ha) (half_unit hb) le_rfl i
  rwa [show 2*(a/2)=a by ring,show 2*(b/2)=b by ring] at H

theorem Fixed.unique_measurements (h : Fixed inputRadius M Q W)
    (ok : certified ws = true) (ha : |a| ≤ 2) :
    ∃! u, Measurements M Q W a u := by
  obtain ⟨u,hu⟩ := h.measured (by positivity) radius_spec.2 (proved (ordinary ok)) ha
  refine ⟨u,hu,fun v hv => ?_⟩
  funext i
  have H := hv.close hu h ok ha ha i
  rwa [sub_self,abs_zero,zero_div,abs_nonpos_iff,sub_eq_zero] at H

/-- The larger of the two discrepancies is bounded above and below by
positive multiples of the difference of the true launch multipliers. -/
theorem Measurements.pair (hu : Measurements M Q W a u) (hv : Measurements M Q W b v)
    (h : Fixed inputRadius M Q W) (ok : certified ws = true)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) {i j : Index} (hij : i ≠ j) :
    |a-b|/75012032 ≤ max |u i-v i| |u j-v j| ∧
      max |u i-v i| |u j-v j| ≤ |a-b|/9600 := by
  have H := (hu.sensitive hv h ok ha hb).bi (half_unit ha) (half_unit hb) le_rfl hij
  rwa [show 2*(a/2)=a by ring,show 2*(b/2)=b by ring] at H

theorem Measurements.identify (hu : Measurements M Q W a u) (hv : Measurements M Q W b v)
    (h : Fixed inputRadius M Q W) (ok : certified ws = true)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) {i j : Index} (hij : i ≠ j)
    (hi : u i = v i) (hj : u j = v j) : a = b := by
  have H := (hu.pair hv h ok ha hb hij).1
  rw [hi,hj,sub_self,sub_self,abs_zero,max_self,div_le_iff₀ (by norm_num),
    zero_mul,abs_nonpos_iff,sub_eq_zero] at H
  exact H

theorem Measurements.diameter (hu : Measurements M Q W a u) (hv : Measurements M Q W b v)
    (h : Fixed inputRadius M Q W) (ok : certified ws = true)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (h₀ : Sec.Match 8 ρ f u) (h₁ : Sec.Match 8 σ f v) :
    |a-b| ≤ 75012032*(ρ+σ) := by
  have H := (hu.sensitive hv h ok ha hb).six (half_unit ha) (half_unit hb) le_rfl h₀ h₁
  rwa [show 2*(a/2)=a by ring,show 2*(b/2)=b by ring] at H

end ThreeBody.Space.Newton.Ribbon.SevenRun
