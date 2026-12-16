module

public import ThreeBody.SpatialWindowSharpRequired

/-! # Two dates are sometimes necessary with a known error bound -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Measurement
namespace Sharp

variable {u v w y : Trial 0}

structure Four (u v w y : Trial 0) : Prop where
  reference : Example u narrow mid 2 0 7
  expanding : Example v narrow outwards 2 8 11
  contracting : Example w narrow inwards 2 (-8) 11
  rest : Example y wide stopped 8 0 (-5/2)

lemma exists_four : ∃ u v w y, Four u v w y := by
  obtain ⟨u,v,w,y,hu,hv,hw,hy⟩ := four
  exact ⟨u,v,w,y,hu,hv,hw,hy⟩

def all_four (u v w y : Trial 0) : Fin 4 → Trial 0 := ![u,v,w,y]

lemma Four.split (h : Four u v w y) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Split u.size v.size w.size δ ∧
      Peak (fun s => y.size s-u.size s) δ 0 := by
  have h₁ := h.expanding.curve.gap h.reference.curve
  have h₂ := (h.contracting.curve.gap h.reference.curve).mirror
  have h₃ := h.rest.curve.gap h.reference.curve
  norm_num at h₁ h₂
  have h₄ : -5/2-(7:ℝ) = -19/2 := by norm_num
  rw [h₄,show (8:ℝ)-2=6 by norm_num,sub_zero] at h₃
  filter_upwards [rising h₁,rising h₂,centered h₃,self_mem_nhdsWithin] with δ hx hy hz hδ
  exact ⟨⟨hδ,hx,hy⟩,hz⟩

lemma actual (xs : Fin 4 → Trial 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, ∀ s ∈ Dates 0 δ, s∈(xs i).life ∧
      Sundman.ordinary ((xs i).path s) := by
  rw [eventually_all]
  intro i
  have hi := (xs i).valid
  have h₀ : Sundman.ordinary ((xs i).path 0) := by rw [hi.position];exact regular_launch hi
  have hx : ∀ᶠ s in 𝓝[≠] (0:ℝ), Sundman.ordinary ((xs i).path s) :=
    (hi.flight.laws _ hi.flight.origin).isolated
  rw [eventually_nhdsWithin_iff] at hx
  have ha : ∀ᶠ s in 𝓝 (0:ℝ), s∈(xs i).life := hi.flight.isOpen.mem_nhds hi.flight.origin
  filter_upwards [on_window (ha.and hx)] with δ hδ
  intro s hs
  have hv := hδ _ ((dates _ _).mp hs)
  refine ⟨hv.1,?_⟩
  by_cases he : s=0
  · exact he.symm ▸ h₀
  exact hv.2 he

/-- Even three equal-mass alternatives with the very same initial
positions can require two readings. One date anywhere in the window
fails to identify them at this tolerance. -/
theorem two_needed :
    ∃ u v w y, Four u v w y ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∀ i, ∀ s ∈ Dates 0 δ, s∈(all_four u v w y i).life ∧
        Sundman.ordinary ((all_four u v w y i).path s)) ∧
      Identify (Ends 0 δ) (fun _ => 4*δ) ![u.size,v.size,w.size] ∧
      ∀ s ∈ Dates 0 δ, ¬Identify {s} (fun _ => 4*δ) ![u.size,v.size,w.size] := by
  obtain ⟨u,v,w,y,h⟩ := exists_four
  refine ⟨u,v,w,y,h,?_⟩
  filter_upwards [h.split,actual (all_four u v w y)] with δ hs ha
  exact ⟨ha,hs.1.both,hs.1.no_date⟩

end Sharp
end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
