module

public import ThreeBody.SpatialRibbonMeasured

/-! # Comparing two physical records at arbitrarily close launch speeds -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover
variable {W : Triple3} {a b : ℝ} {u v : Index → ℝ} {η : ℚ}

/-- Uniform control of the difference of the two errors. This vanishes
with the gap of the launch parameters, even at the release from rest. -/
theorem Row.controls (hu : Row M Q W a u) (hv : Row M Q W b v)
    (h : Fixed r M Q W) (hm : 0 < m) (hr : r ≤ 1/65536)
    (ok : check m r ws = true) (hk : varied m r η ws = true)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    Sec.Controls η (a/2) (b/2) u v := by
  obtain ⟨D,F,τ,H,_,ht,rfl⟩ := hu
  obtain ⟨D',G,σ,J,_,hs,rfl⟩ := hv
  have hq := h.shared hm a b
  have hn := h.constants.near hr
  obtain ⟨_,_,ξ,hξ⟩ := physical (b₁ := seed m r) (C := settings m r) Family.reference
    hn H (half_unit ha) hq.place hq.speed ok
  obtain ⟨_,_,ζ,hζ⟩ := physical (b₁ := seed m r) (C := settings m r) Family.reference
    hn J (half_unit hb) hq.rightQ hq.rightV ok
  rw [extra_spec] at hk
  have ht' : Listing (units m) F (a/2) 0 12 (targets m) ξ := by
    simpa only [settings,Rat.cast_ofNat] using hξ
  have hs' : Listing (units m) G (b/2) 0 12 (targets m) ζ := by
    simpa only [settings,Rat.cast_ofNat] using hζ
  rw [←same_readings hm (half_unit ha) ht' ht,←same_readings hm (half_unit hb) hs' hs]
  exact Sec.slots (C := settings m r) Family.reference hn (half_unit ha) (half_unit hb)
    H J hq ok hk (calibrated hm) hξ hζ

theorem Measurements.controls (hu : Measurements M Q W a u) (hv : Measurements M Q W b v)
    (h : Fixed r M Q W) (hm : 0 < m) (hr : r ≤ 1/65536)
    (ok : check m r ws = true) (hk : varied m r η ws = true)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    Sec.Controls η (a/2) (b/2) u v :=
  (hu.record h hm hr ok ha).controls (hv.record h hm hr ok hb) h hm hr ok hk ha hb

end ThreeBody.Space.Newton.Ribbon.SevenRun
