module

public import ThreeBody.SpatialSimilarityLeast
public import ThreeBody.SpaceFlyoutCoulombImpactKnownOrders

/-! # Moving a first collision to any positive date, including motions with finite endpoints -/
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


namespace Dates
open Resolution Similarity
variable {l : ℝ} {X : Trial t} {Y : Trial s}

def First (X : Trial t) :=
  0<t ∧ X.hit ∧ ∀ u ∈ Ico 0 t, u∈X.life ∧ Sundman.ordinary (X.path u)

lemma longer (hl : 0<l) (hs : 0<s) (ht : l^3*s=t) (hx : First X) :
    ∃ Y : Trial s, Y.mass=X.mass ∧ First Y ∧
      Y.energy=l^2*X.energy ∧ Y.spin=(l⁻¹)^2*X.spin ∧
      Parameters.signal Y=Similarity.change l (Parameters.signal X) := by
  obtain ⟨g,hg,he⟩ := Similarity.maximal hl X.valid
  have hh : l^3*s∈X.life := ht.symm ▸ X.inside
  let Y : Trial s := ⟨_,_,_,_,_,hg,hh⟩
  refine ⟨Y,rfl,⟨hs,?_,?_⟩,Similarity.energy hl,?_,?_⟩
  · change ¬Sundman.ordinary (g s)
    rw [he _ hh,Similarity.motion,ht,Scale.regular_iff (by positivity)]
    exact hx.2.1
  · intro u hu
    obtain ⟨ha,hb⟩ := hx.2.2 (l^3*u) ⟨mul_nonneg (pow_pos hl _).le hu.1,
      (mul_lt_mul_of_pos_left hu.2 (pow_pos hl 3)).trans_eq ht⟩
    refine ⟨ha,?_⟩
    change Sundman.ordinary (g u)
    rw [he _ ha,Similarity.motion,Scale.regular_iff (by positivity)]
    exact hb
  · change spinSquare X.mass ((l^2)⁻¹ • X.start) (l • X.speed)=_ * spinSquare _ _ _
    rw [spinSquare,spinSquare,Similarity.vector hl,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hl).le,mul_pow]
  have hf : chart Y.size s =ᶠ[𝓝 0] chart (inertiaAt X.mass (Similarity.motion l X.path)) s := by
    filter_upwards [(cube_near s).eventually (hg.flight.isOpen.mem_nhds Y.inside)] with u hu
    exact congrArg X.mass.spread (he _ hu)
  funext n
  exact (term_eq hf n).trans
    (Similarity.row (analytic_chart X.valid (regular_launch X.valid) X.inside) ht n)

def Tie (M : Masses) (n : ℕ) (t : ℝ) :=
  ∃ X Y : Trial t, X.mass=M ∧ Y.mass=M ∧ First X ∧ First Y ∧
    X.agrees Y n ∧ ¬X.agrees Y 20

end Dates
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
