module

public import ThreeBody.SpaceFlyoutRadialCalendar

/-! # One true minimum and one true maximum in each late cycle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
namespace Schedule
variable {n θ C : ℝ} {p : ℝ → ℝ} (g : Schedule f a n θ p T C)
include g

lemma observe {b : ℝ} (hb : p T ≤ b) : ∃! t, T ≤ t ∧ p t = b := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Ici g.continuous g.reaches hb
  exact ⟨t,⟨ht,he⟩,fun u hu => g.increasing.injOn hu.1 ht (hu.2.trans he.symm)⟩

lemma pericenter (k : ℤ) (hk : p T ≤ (k:ℝ)*(2*π)) :
    ∃! t, T ≤ t ∧ p t = (k:ℝ)*(2*π) ∧ Low (lengthAt f) t ∧
      |t-((k:ℝ)*(2*π)-θ)/n| * t^2 ≤ C ∧ lengthAt f t*t^4 ≤ C ∧
      (pair (f t) = 0 ↔ BoundedPair.turn f t = 0) := by
  obtain ⟨t,⟨ht,he⟩,hu⟩ := g.observe hk
  obtain ⟨hl,hb,hi⟩ := g.lower t ht ((g.minima t ht).mpr ⟨k,he.symm⟩)
  exact ⟨t,⟨ht,he,hl,he ▸ g.timing t ht,hb,hi⟩,fun u h => hu u ⟨h.1,h.2.1⟩⟩

lemma apocenter (k : ℤ) (hk : p T ≤ π+(k:ℝ)*(2*π)) :
    ∃! t, T ≤ t ∧ p t = π+(k:ℝ)*(2*π) ∧ High (lengthAt f) t ∧
      |t-(π+(k:ℝ)*(2*π)-θ)/n| * t^2 ≤ C ∧ |lengthAt f t-2*a| * t^3 ≤ C := by
  obtain ⟨t,⟨ht,he⟩,hu⟩ := g.observe hk
  obtain ⟨hl,hb⟩ := g.upper t ht ((g.maxima t ht).mpr ⟨k,he.symm⟩)
  exact ⟨t,⟨ht,he,hl,he ▸ g.timing t ht,hb⟩,fun u h => hu u ⟨h.1,h.2.1⟩⟩

lemma later {b : ℝ} : ∃ u, b < u ∧ IsLocalMin (lengthAt f) u := by
  obtain ⟨k,hk⟩ := exists_int_gt (p (max b T)/(2*π))
  have hi := (div_lt_iff₀ (mul_pos two_pos pi_pos)).mp hk
  obtain ⟨u,⟨hu,he⟩,_⟩ := g.observe
    ((g.increasing.monotoneOn (show T ∈ Ici T from le_rfl) (le_max_right b T) (le_max_right b T)).trans hi.le)
  rw [←he] at hi
  have hm := (g.increasing.lt_iff_lt (le_max_right b T) hu).mp hi
  exact ⟨u,(le_max_left _ _).trans_lt hm,(g.minima u hu).mpr ⟨k,he.symm⟩⟩

end Schedule

/-- A single calendar enumerates the actual close passages. At every
sufficiently late integer cycle, one strict minimum occurs near phase
zero and one strict maximum near phase π. All errors are in real time.
The inner pair may or may not collide. -/
theorem calendar (H : Ejection.Journey M e D f) (i : Outcome D f)
    (hs : ¬ Detection.Hyperbolic M D f) :
    ∃ (l θ : ℝ) (W : E) (p : ℝ → ℝ) (T C : ℝ), 0 < l ∧ 0 < ‖W‖ ∧
      Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
      innerMass M*l^2 = outerMass M*‖W‖^2 - 2*e ∧
      Close (lengthAt f) (radial (gm M) l θ) ∧
      Schedule f (gm M/l^2) (l^3/gm M) θ p T C := by
  obtain ⟨g,W,_,_,hW,hw,h⟩ := make_clock H i ((i.singular_iff H).mp hs).1
  obtain ⟨T,C,hc⟩ := g.schedule
  exact ⟨g.root,g.angle,W,g.phase,T,C,g.positive,hw,hW,h,g.estimate,hc⟩

end RadialPhase
end Tidal

end ThreeBody.Space
