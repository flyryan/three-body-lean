module

public import ThreeBody.SpatialWeighedDimension
public import ThreeBody.SpatialAnalyticSafetyCommon

/-! # Common initial dates in all five physical observation problems -/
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


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}
open MeasurementDimension
open Parameters (Sensor result query)
variable {r₀ : Prior} {m : ℕ} {F₀ : Sensor}
namespace Prior
variable {u₀ v₀ : Prior}

variable {x₀ y₀ : u₀.Point}
variable {U₀ : Set u₀.Point}


/-- For nonzero or unspecified spin one may insist on global motions
with positive angular momentum magnitude. A specified zero is kept zero. -/
def Eligible (M : Masses) (u₀ : Prior) (X : Trial t) :=
  X.mass=M ∧ Dates.First X ∧ u₀.holds X.energy X.spin ∧
    (u₀.spin ≠ some 0 → X.life=univ ∧ 0<X.spin)

lemma launch (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) (hx : x₀∈u₀.region M) :
    ∃ (t : ℝ) (X : Trial t), u₀.Eligible M X ∧
      Parameters.signal X=record (u₀.datum M ℓ x₀) := by
  obtain ⟨ha,hb⟩ := actual hl hk hx
  obtain ⟨t,Q,V,D,f,j⟩ := (Resolution.at_scale ha hb).exists
  have he := j.whole
  have hu := known hl hx
  rw [he.signed,he.square] at hu
  refine ⟨t,j.trial,⟨rfl,⟨j.run.positive,j.hit,j.run.before⟩,hu,?_⟩,funext he.reads⟩
  intro hs
  have hv : (u₀.datum M ℓ x₀).p^2 < (u₀.datum M ℓ x₀).V := by
    have h := (sq_nonneg _).trans_lt (hx.2.2.resolve_left hs)
    exact lt_add_of_pos_right _ (pos_of_mul_pos_right h (sub_pos.mpr hx.2.1).le)
  refine ⟨j.global hv,?_⟩
  rw [←he.square,Lift.spin]
  exact mul_pos (pow_pos ha.size _) (sub_pos.mpr hv)

lemma restart (hx : u₀.Eligible M X)
    (hc : Safety.CanStart (Parameters.signal X) s) :
    ∃ Y : Trial s, u₀.Eligible M Y ∧ Parameters.signal Y=Parameters.signal X := by
  obtain ⟨hm,hh,he,hg⟩ := hx
  obtain ⟨Y,h₀,h₁,h₂,h₃,_,h₄,h₅⟩ := hc X hh.2.1 rfl
  refine ⟨Y,⟨h₀.trans hm,h₁,by rwa [h₂,h₃],fun hs => ?_⟩,h₅⟩
  exact ⟨h₄ (hg hs).1,by rw [h₃]; exact (hg hs).2⟩

def Realizes (M : Masses) (ℓ : ℝ) (u₀ : Prior) (U₀ : Set u₀.Point) (s : ℝ) :=
  ∀ x∈U₀, ∃ X : Trial s, u₀.Eligible M X ∧ Parameters.signal X=record (u₀.datum M ℓ x)

theorem uniform (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) (ho : IsOpen U₀)
    (hu : U₀.Nonempty) (hd : U₀⊆u₀.region M) :
    ∃ B : Set u₀.Point, IsOpen B ∧ B.Nonempty ∧ B⊆U₀ ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), u₀.Realizes M ℓ B s := by
  have hf (n) : ContinuousOn (fun x => record (u₀.datum M ℓ x) n) U₀ :=
    fun _ h => (reading (hd h) n).continuousAt.continuousWithinAt
  have hp (x) (h : x∈U₀) : Safety.PhysicalAt (record (u₀.datum M ℓ x)) := by
    obtain ⟨t,X,hX,hj⟩ := launch hl hk (hd h)
    exact ⟨t,X,hX.2.1.2.1,hj⟩
  obtain ⟨B,ha,hb,hc,h⟩ := Safety.common (fun x => record (u₀.datum M ℓ x)) ho hu hf hp
  refine ⟨B,ha,hb,hc,?_⟩
  filter_upwards [h] with s hs
  intro x hx
  obtain ⟨t,X,hX,hj⟩ := launch hl hk (hd (hc hx))
  rw [←hj]
  exact restart hX (by rw [hj]; exact hs x hx)

end Prior
end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
