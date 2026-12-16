module

public import ThreeBody.SpatialSplitRecord

/-! # Separating two systems with just the size record -/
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

namespace TurningRay
variable {r₀ : ℝ}

variable {x y : Trial t} {r u a : ℝ}

lemma Witness.angle (h : Witness x y r u a) :
    x.angularTest≠0 ∧ y.angularTest≠0 := by
  obtain ⟨hx,hy,hh,hd,_⟩ := h.split.two
  have hd' : ¬y.same x := fun hs => h.split.separate (hs.all_orders _).symm
  exact ⟨(Double.Trial.separates hx hh hd).mp h.split.separate,
    (Double.Trial.separates hy hh.symm hd').mp (fun he => h.split.separate he.symm)⟩

/-- Even the energy and slope can be prescribed independently. -/
theorem any_energy (G e r : ℝ) (hG : 0<G) (hu : u^2≤1/100) (hn : u≠0) :
    ∃ M N : Masses, M.G=G ∧ N.G=G ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (x y : Trial t) (a : ℝ),
        x.mass=M ∧ y.mass=N ∧ x.energy=e ∧ deriv x.size t=2*r ∧
        Witness x y r u a := by
  let a := 9*(e-(r^2+V₀ u)/2+B)/(5*L₀)
  obtain ⟨M,N,hg,hg',h⟩ := realize G r a hG hu hn
  refine ⟨M,N,hg,hg',?_⟩
  filter_upwards [h] with t ht
  obtain ⟨x,y,hx,hy,h⟩ := ht
  refine ⟨x,y,a,hx,hy,?_,h.slope,h⟩
  rw [h.signed]
  unfold a
  have hl := L_pos
  field_simp
  ring

theorem Witness.free (h : Witness x y r u 0) (hr : r≠0) :
    x.ExactlyTwoFree y 16 ∧ (∀ w, x.agrees w 17 → x.same w) ∧
      (∀ w, y.agrees w 17 → y.same w) := by
  obtain ⟨hx,hy⟩ := h.signal hr rfl
  exact ⟨h.split.two.free (by decide) hx,
    fun _ hw => h.split.left.free (by decide) hx hw,
    fun _ hw => h.split.right.free (by decide) hy hw⟩

theorem graph_only (G r : ℝ) (hG : 0<G) (hr : r≠0)
    (hu : u^2≤1/100) (hn : u≠0) :
    ∃ M N : Masses, M.G=G ∧ N.G=G ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x y : Trial t,
        x.mass=M ∧ y.mass=N ∧ Witness x y r u 0 ∧
        x.ExactlyTwoFree y 16 ∧ (∀ w, x.agrees w 17 → x.same w) ∧
          (∀ w, y.agrees w 17 → y.same w) := by
  obtain ⟨M,N,hg,hg',h⟩ := realize G r 0 hG hu hn
  refine ⟨M,N,hg,hg',?_⟩
  filter_upwards [h] with t ht
  obtain ⟨x,y,hx,hy,hh⟩ := ht
  exact ⟨x,y,hx,hy,hh,hh.free hr⟩

end TurningRay
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
