module

public import ThreeBody.SpatialSpacingAdjacent

/-! # Accumulation and consecutive spacing in the original input units -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {e L c : ℝ} (H : Curve φ)

def width (n : ℕ) := H.contact n-H.contact (n+1)

lemma positive_width (n : ℕ) : 0 < width H n := sub_pos.mpr (H.ordered (Nat.lt_succ_self _))

/-- The factor two in the spacing law requires control over one
additional orbit. The offset limit alone would be insufficient. -/
structure Laws (c : ℝ) : Prop where
  smooth : ContDiffAt ℝ 1 φ H.tuned
  positive : 0 < c
  offset : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(H.contact n-H.tuned)) atTop (𝓝 c)
  spacing : Tendsto (fun n : ℕ => ((n:ℝ)+1)^3*width H n) atTop (𝓝 (2*c))

theorem from_orbit (hv : ContDiffAt ℝ 1 φ H.tuned)
    (F : Sweep (φ H.tuned) H.tuned)
    (hr : Average.Realization (φ H.tuned) H.tuned e F.D F.f L) :
    ∃ P > 0, Tendsto (fun n : ℕ => F.date n / ((n:ℝ)+1)) atTop (𝓝 P) ∧
      Laws H (2*√L/P^2/response H) := by
  obtain ⟨l,θ,W,d,m,_⟩ := hr.formula
  obtain ⟨phase,T,C,g⟩ := m.phases
  obtain ⟨P,hp,hq,hc⟩ := calibrated H hv F hr
  have hs := separation H hv F hr m
  have hh : 2*π/(l^3/2) = P := tendsto_nhds_unique (F.period g) hq
  have hd := slope_lower H hv
  have hl := hr.positive
  refine ⟨P,hp,hq,hv,by positivity,hc,?_⟩
  dsimp only at hs
  rw [hh] at hs
  rw [show 2*(2*√L/P^2/response H)=4*√L/P^2/response H by ring]
  exact hs

theorem exists_constant (hv : ContDiffAt ℝ 1 φ H.tuned) : ∃ c, Laws H c := by
  obtain ⟨F⟩ := H.pull H.result.1
  obtain ⟨L,hr⟩ := Average.realize (H.chosen F)
  obtain ⟨_,_,_,hc⟩ := from_orbit H hv F hr
  exact ⟨_,hc⟩

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
