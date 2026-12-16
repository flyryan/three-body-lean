module

public import ThreeBody.SpatialSimilarityScale
public import ThreeBody.SpatialSimilarityTerms

/-! # A prespecified first collision date with the same masses and gravity -/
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


namespace Similarity
variable {l : ℝ} {X : Trial t} {Y : Trial s}

def Eligible (G : ℝ) (X : Trial t) : Prop :=
  X.mass.G=G ∧ X.life=univ ∧ 0<t ∧ X.hit ∧ 0<X.spin ∧
    ∀ u ∈ Ico 0 t, Sundman.ordinary (X.path u)

lemma eligible {W : Set Parameters.Params} (hx : Parameters.First W G X) : Eligible G X :=
  ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1,hx.2.2.2.2.2.1⟩

def change (l : ℝ) (J : Coeff) : Coeff := fun n => weight l n * J n

theorem adjust (hl : 0<l) (hs : 0<s) (ht : l^3*s=t) (hx : Eligible G X) :
    ∃ Y : Trial s, Eligible G Y ∧ Y.mass=X.mass ∧
      Y.energy=l^2*X.energy ∧ Y.spin=(l⁻¹)^2*X.spin ∧
      Parameters.signal Y=change l (Parameters.signal X) := by
  obtain ⟨hg,hd,_,hh,hp,hb⟩ := hx
  have H := X.valid
  rw [hd] at H
  let Y : Trial s := ⟨X.mass,_,_,univ,_,global hl H,mem_univ _⟩
  have he : Y.spin=(l⁻¹)^2*X.spin := by
    change spinSquare X.mass ((l^2)⁻¹ • X.start) (l • X.speed)=_ * spinSquare _ _ _
    rw [spinSquare,spinSquare,vector hl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,
      mul_pow]
  refine ⟨Y,⟨hg,rfl,hs,?_,by rw [he]; exact mul_pos (by positivity) hp,?_⟩,rfl,energy hl,he,?_⟩
  · change ¬Sundman.ordinary (motion l X.path s)
    rw [motion,ht,Scale.regular_iff (by positivity)]
    exact hh
  · intro u hu
    change Sundman.ordinary (motion l X.path u)
    rw [motion,Scale.regular_iff (by positivity)]
    exact hb _ ⟨mul_nonneg (pow_pos hl _).le hu.1,
      (mul_lt_mul_of_pos_left hu.2 (pow_pos hl 3)).trans_eq ht⟩
  funext n
  exact row (analytic_chart X.valid (regular_launch X.valid) X.inside) ht n

lemma scale_exists (hs : 0<s) (ht : 0<t) : ∃ l : ℝ, 0<l ∧ l^3*s=t := by
  refine ⟨(t/s)^((↑(3:ℕ):ℝ)⁻¹),Real.rpow_pos_of_pos (div_pos ht hs) _,?_⟩
  rw [Real.rpow_inv_natCast_pow (div_pos ht hs).le (by decide),div_mul_cancel₀ _ hs.ne']

end Similarity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
