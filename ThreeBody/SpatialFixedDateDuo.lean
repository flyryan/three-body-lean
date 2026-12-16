module

public import ThreeBody.SpatialFixedDateScale

/-! # Two competing global orbits with strict energy and angular momentum bounds -/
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

open Alternatives
variable {Q' V' : Triple3} {b₀ : Bool}

structure Duo (n : ℕ) (moving : Bool) (M : Masses) (Q V Q' V' : Triple3)
    (f g : ℝ → Triple3) (t : ℝ) : Prop where
  first : Passage M Q V f t moving
  second : Passage M Q' V' g t moving
  boundary : Boundary n M Q V Q' V' univ univ f g t
  spin : 0<spinSquare M Q V ∧ spinSquare M Q V<spinSquare M Q' V'
  energy : M.energyOf Q' V'<M.energyOf Q V ∧ M.energyOf Q V<0

lemma spin_change (hl : 0<l) :
    spinSquare M ((l^2)⁻¹ • P) (l • V)=(l⁻¹)^2*spinSquare M P V := by
  rw [spinSquare,spinSquare,Similarity.vector hl,norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr hl).le,mul_pow]

theorem Duo.rescale (j : Duo n b₀ M Q V Q' V' f g t)
    (hl : 0<l) (hs : 0<s) (ht : l^3*s=t) :
    Duo n b₀ M ((l^2)⁻¹ • Q) (l • V) ((l^2)⁻¹ • Q') (l • V')
      (Similarity.motion l f) (Similarity.motion l g) s := by
  have a := j.first.scale hl hs ht
  have b := j.second.scale hl hs ht
  have he : M.energyOf ((l^2)⁻¹ • Q') (l • V')<M.energyOf ((l^2)⁻¹ • Q) (l • V) := by
    rw [Similarity.energy hl,Similarity.energy hl]
    exact mul_lt_mul_of_pos_left j.energy.1 (pow_pos hl 2)
  refine ⟨a,b,⟨a.maximal,b.maximal,mem_univ _,mem_univ _,collision a.hit,j.boundary.base,
    he.ne',?_,?_⟩,?_,he,?_⟩
  · exact (match_scale j.first.maximal j.second.maximal hl ht).mpr j.boundary.same
  · exact mt (match_scale j.first.maximal j.second.maximal hl ht).mp j.boundary.split
  · rw [spin_change hl,spin_change hl]
    exact ⟨mul_pos (by positivity) j.spin.1,mul_lt_mul_of_pos_left j.spin.2 (by positivity)⟩
  rw [Similarity.energy hl]
  exact mul_neg_of_pos_of_neg (by positivity) j.energy.2

/-- The two alternatives exhaust the possibilities already at order 16.
The next coefficient after the last agreement resolves the choice. -/
theorem Duo.exhausts (j : Duo n b₀ M Q V Q' V' f g t) :
    ¬FixedOrbit M Q V Q' V' univ univ f g ∧
    (∀ {P₀ V₀ : Triple3} {D₀ : Set ℝ} {f₀ : ℝ → Triple3},
      MaximalFlight M P₀ V₀ D₀ f₀ →
      ((t∈D₀ ∧ Jet 16 (inertiaAt M f) t (inertiaAt M f₀) t) ↔
        FixedOrbit M Q V P₀ V₀ univ D₀ f f₀ ∨ FixedOrbit M Q' V' P₀ V₀ univ D₀ g f₀)) ∧
    ∀ k, (Identifies k M Q V univ f t ↔ n<k) ∧
      (Identifies k M Q' V' univ g t ↔ n<k) := by
  refine ⟨j.boundary.separated,?_,fun k =>
    ⟨j.boundary.threshold k,j.boundary.reverse.threshold k⟩⟩
  intro P₀ V₀ D₀ f₀ H
  have h := j.boundary
  constructor
  · rintro ⟨ht,hj⟩
    obtain ⟨e₁,he⟩ := arbitrary h.left h.day h.hit
    rcases he H ht (hj.mono (by decide : 8≤16)) with he₀|he₀
    · exact Or.inl ((sixteen_orbit h.left H he₀ h.day h.hit).mp ⟨ht,hj⟩)
    have he' : M.energyOf Q' V'=e₁ := (he h.right h.day'
      (h.same.mono ((by decide : 8≤16).trans h.base))).resolve_left (Ne.symm h.energy)
    exact Or.inr ((sixteen_orbit h.right H (he₀.trans he'.symm) h.day'
      h.reverse.hit).mp ⟨ht,fun k hk => ((h.same.mono h.base) k hk).symm.trans (hj k hk)⟩)
  intro ho
  have hf := (h.both H).mpr ho
  exact ⟨hf.1,hf.2.mono h.base⟩

end Dates
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
