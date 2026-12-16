module

public import ThreeBody.SpatialSimilarityObserve

/-! # A whole interval of answers remains after eight questions at any fixed date -/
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

open Parameters
variable {m : ℕ} {F₀ : Parameters.Sensor}

def SmoothScaled (F₀ : Parameters.Sensor) : Prop :=
  ∀ l : ℝ, 0<l → Parameters.Regular (fun p J => F₀ p (change l J)) Parameters.domain

theorem scaled_query (p : List ℝ → ℕ) : SmoothScaled (Parameters.query p) :=
  fun l _ past _ _ =>
    (contDiffAt_const (c:=weight l (p past))).mul (Parameters.reading (p past)).contDiffAt

/-- Every member is an all-time orbit with separate bodies from the
start until the same prespecified first collision. All share the chosen
gravity. They give the same adaptive answers, while a single coefficient
spans a whole interval. -/
def Ambiguous (G t : ℝ) (F₀ : Parameters.Sensor) (m : ℕ) : Prop :=
  ∃ k∈Sparse.nine, ∃ (out : List ℝ) (a b : ℝ), a<b ∧
    ∀ v∈Icc a b, ∃ X : Trial t, Eligible G X ∧
      result F₀ (Parameters.signal X) m=out ∧ Parameters.signal X k=v

theorem interval (hs : 0<s) (hg : 0<G) (hm : m<9) (hf : SmoothScaled F₀) :
    Ambiguous G s F₀ m := by
  obtain ⟨t,ht,h⟩ := ((eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)).and
    (Window.local_interval open_domain inhabited (Subset.refl _))).exists
  obtain ⟨l,hl,he⟩ := scale_exists hs ht
  obtain ⟨k,hk,out,c,d,hcd,h₀⟩ := h G hg _ m hm (hf l hl)
  have hw := positive hl k
  refine ⟨k,hk,out,weight l k*c,weight l k*d,mul_lt_mul_of_pos_left hcd hw,?_⟩
  rintro v ⟨hv,hv'⟩
  obtain ⟨X,hx,ha,hj⟩ := h₀ (v/weight l k)
    ⟨(le_div_iff₀ hw).mpr (by rwa [mul_comm]),(div_le_iff₀ hw).mpr (by rwa [mul_comm])⟩
  obtain ⟨Y,hY,_,_,_,hy⟩ := adjust hl hs he (eligible hx)
  refine ⟨Y,hY,?_,?_⟩
  · rw [hy]
    exact (MeasurementDimension.pullback F₀ (change l) (Parameters.signal X) [] m).symm.trans ha
  rw [hy,change,hj,mul_div_cancel₀ _ hw.ne']

theorem any_policy (hs : 0<s) (hg : 0<G) (hm : m<9) (policy : List ℝ → ℕ) :
    Ambiguous G s (Parameters.query policy) m :=
  interval hs hg hm (scaled_query policy)

end Similarity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
