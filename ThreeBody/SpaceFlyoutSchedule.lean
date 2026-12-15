module

public import ThreeBody.SpaceFlyoutMotion

/-! # A rational observation schedule which reaches every escape -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Detect
open Tidal.Detection (Hyperbolic eventual_iff)
variable {M : Masses} {e t u : ℝ} {z : ℝ → Phase} {D : Set ℝ}
  {Q V P Z : Triple3} {f : ℝ → Triple3} {s : System}

/-- No attempt to divide by the physical clock speed at a contact is
needed. Equal steps in the compactified coordinate need not correspond
to equal steps of physical time. -/
theorem succeeds_late (H : Start s.physical Q V z) (H₀ : Sundman.ordinary Q)
    (A : MaximalFlight s.physical Q V D f) (h : Hyperbolic s.physical D f) :
    ∀ᶠ u : ℝ in atTop, Seen s (unpack (globe s.physical (s.physical.energyOf Q V) z u)) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventual_iff A).mp h)
  have he := ((H.maximal H₀).unique A).1
  have ht := (hT T le_rfl).1
  rw [←he,←H.motion.globe_range] at ht
  obtain ⟨u,rfl⟩ := ht
  filter_upwards [eventually_ge_atTop u] with v hv
  exact (physical_at H H₀ A v).2.mpr (hT _ (H.motion.globe_strict.monotone hv)).2

theorem observed_escape (H : Start s.physical Q V z) (H₀ : Sundman.ordinary Q)
    (A : MaximalFlight s.physical Q V D f)
    (h : Seen s (unpack (globe s.physical (s.physical.energyOf Q V) z u))) :
    Hyperbolic s.physical D f := by
  obtain ⟨ht,hs⟩ := physical_at H H₀ A u
  exact (hs.mp h).hyperbolic ht A

/-- One explicit computable schedule cofinal in the open unit disk. -/
def cut (m : ℕ) : ℚ := m / ((m:ℚ)+1)

lemma cut_in (m : ℕ) : |cut m| < 1 := by
  rw [cut,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  linarith

lemma covers {x : ℝ} (hx : x < 1) : ∀ᶠ m : ℕ in atTop, x < (cut m : ℝ) := by
  have hd : 0 < 1-x := by linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (x/(1-x)))]
    with m hm
  rw [div_lt_iff₀ hd] at hm
  simp only [cut,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one]
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem reaches {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun m : ℕ => expanded δ (cut m)) atTop atTop := by
  apply tendsto_atTop.2
  intro u
  have hu := abs_lt.mp (compressed_inside δ u)
  filter_upwards [covers hu.2] with m hm
  have ht := expanded_strict hd hu (abs_lt.mp (Reading.interior (cut_in m))) hm
  rw [expanded_compressed hd] at ht
  exact ht.le

theorem disk_late (H : Start s.physical Q V z) (H₀ : Sundman.ordinary Q)
    (A : MaximalFlight s.physical Q V D f) (h : Hyperbolic s.physical D f) :
    ∀ᶠ m : ℕ in atTop,
      Seen s (unpack (diskPath s.physical (s.physical.energyOf Q V) z (cut m))) :=
  (reaches (width_pos _ _)).eventually (succeeds_late H H₀ A h)

end Detect
end Enclosures

end ThreeBody.Space
