module

public import ThreeBody.SpatialParityClass

/-! # Ambiguity after any seventh order at every positive collision date -/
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


namespace Parity
open Weighed
open Many (Units Realizes empty)
variable {X Y : Trial t} {j : Data} {m : ℕ} {K T₀ ε ρ z' y₀ : ℝ} {u₀ : Units M}

variable {Z W : Trial t}

theorem Quartet.adjust (h : Quartet M X Y Z W) (hs : 0<s) :
    ∃ X Y Z W : Trial s, Quartet M X Y Z W := by
  obtain ⟨l,hl,ht⟩ := Similarity.scale_exists hs h.a.eligible.2.2.1
  obtain ⟨X',ha,h₁,hx⟩ := h.a.adjust hl hs ht
  obtain ⟨Y',hb,h₂,hy⟩ := h.b.adjust hl hs ht
  obtain ⟨Z',hc,h₃,hz⟩ := h.c.adjust hl hs ht
  obtain ⟨W',hd,h₄,hw⟩ := h.d.adjust hl hs ht
  refine ⟨X',Y',Z',W',ha,hb,hc,hd,?_,?_,?_,?_⟩
  · rw [h₁,h₂,h.first]
  · rw [h₃,h₄,h.second]
  · rw [h₁,h₃]
    exact mt (mul_left_cancel₀ (pow_pos hl _).ne') h.different
  rw [hx,hy,hz,hw]
  exact h.test.change hl

theorem Quartet.rotate (h : Quartet M X Y Z W) :
    Quartet (masses M) (Dates.rotate X) (Dates.rotate Y) (Dates.rotate Z) (Dates.rotate W) := by
  have eq (X : Trial t) : Parameters.signal (Dates.rotate X)=Parameters.signal X := by
    unfold Parameters.signal
    rw [Dates.same]
  have ev (X : Trial t) : (Dates.rotate X).energy=X.energy :=
    Ejection.Cycle.energy X.mass X.start X.speed
  refine ⟨h.a.rotate,h.b.rotate,h.c.rotate,h.d.rotate,?_,?_,?_,?_⟩
  · rw [ev,ev,h.first]
  · rw [ev,ev,h.second]
  · rw [ev,ev]
    exact h.different
  rw [eq,eq,eq,eq]
  exact h.test

lemma mixed (hm : M.m₂≠M.m₃) (ht : 0<t) :
    ∃ X Y Z W : Trial t, Quartet M X Y Z W := by
  obtain ⟨u₀⟩ := Many.units M
  obtain ⟨_,_,_,_,_,h⟩ := ready u₀
  obtain ⟨_,_,_,_,_,he⟩ := (h.trials hm).exists
  exact he.adjust ht

/-- Unequal here means simply that the three are not all the same. -/
theorem four (hm : ¬Sample.Equal M) (ht : 0<t) :
    ∃ X Y Z W : Trial t, Quartet M X Y Z W := by
  by_cases h : M.m₁=M.m₂
  · exact mixed (by rw [←h]; exact fun h' => hm ⟨h,h'⟩) ht
  obtain ⟨_,_,_,_,he⟩ := mixed (M:=masses (masses M)) h ht
  exact ⟨_,_,_,_,he.rotate⟩

end Parity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
