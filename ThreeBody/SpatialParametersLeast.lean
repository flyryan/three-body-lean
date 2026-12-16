module

public import ThreeBody.SpatialParametersLaunch

/-! # Nine is the least number of adaptive coefficient queries for finite orbit ambiguity -/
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


namespace Parameters
open MeasurementDimension
open Lift.Sparse
variable {a b : Params} {j : Data}

variable {m : ℕ} {F₀ : Sensor} {U : Set Params} {X Y : Trial t}

/-- Every representative is an actual motion agreeing with the
observations. The rival need not be known to have a collision. -/
def Covers (X : Trial t) (F : Sensor) (m k : ℕ) : Prop :=
  ∃ S : Finset (Trial t), S.card≤k ∧
    (∀ Y∈S, result F (signal X) m=result F (signal Y) m) ∧
    ∀ Y, result F (signal X) m=result F (signal Y) m → ∃ Z∈S, Z.same Y

lemma Many.fails (h : Many F₀ U G m) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ X : Trial t, First U G X ∧
      ∀ k, ¬Covers X F₀ m k := by
  classical
  obtain ⟨k,_,_,ht⟩ := h
  filter_upwards [ht] with t h
  obtain ⟨Z,hZ,ho,hi,_⟩ := h
  refine ⟨Z 0,hZ 0,?_⟩
  rintro _ ⟨S,_,_,hs⟩
  have hr (v : ℝ) : ∃ z : ↥S, z.val.same (Z v) := by
    obtain ⟨z,hz,he⟩ := hs (Z v) ((ho 0).trans (ho v).symm)
    exact ⟨⟨z,hz⟩,he⟩
  choose f hf using hr
  have hinj : Function.Injective f := by
    intro a b hab
    have hh := (hf a).all_orders k
    rw [hab] at hh
    exact hi ((term_jet _ _ _ _ _).mp (hh.symm.trans ((hf b).all_orders _)) k le_rfl)
  exact _root_.Infinite.not_finite (Finite.of_injective f hinj)

def fixed (past : List ℝ) : ℕ := [0,3,4,6,8,10,12,14,16][past.length]?.getD 0

theorem schedule (J : Coeff) :
    result (query fixed) J 9=[J 16,J 14,J 12,J 10,J 8,J 6,J 4,J 3,J 0] := by rfl

lemma same_answers :
    result (query fixed) (signal X) 9=result (query fixed) (signal Y) 9 ↔
      Sparse.meets Sparse.nine X Y := by
  rw [schedule,schedule]
  simp only [List.cons.injEq,and_true,Sparse.meets,Sparse.nine,Resolve.eight,signal,
    Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  tauto

theorem upper (hx : X.hit) : Covers X (query fixed) 9 480 := by
  obtain ⟨S,hs,hm,hc⟩ := nine_enough hx
  exact ⟨S,hs,fun _ h => same_answers.mpr (hm _ h),fun _ h => hc _ (same_answers.mp h)⟩

def Solves (F : Sensor) (m : ℕ) :=
  ∀ {t : ℝ} (X : Trial t), X.hit → ∃ k, Covers X F m k

theorem lower (hf : Regular F₀ U) (ho : IsOpen U) (hu : U.Nonempty) (hd : U⊆domain)
    (h : Solves F₀ m) : 9≤m := by
  by_contra! hm
  obtain ⟨t,X,hX,hf⟩ := (many hm ho hu hd hf (one_pos : (0:ℝ)<1)).fails.exists
  obtain ⟨k,hk⟩ := h X hX.2.2.2.1
  exact hf k hk

/-- The least number is nine, even allowing each requested order to
depend on every previous answer. The order itself can be arbitrarily high.
The required finite list size may depend on the actual input. -/
theorem least :
    IsLeast {m | ∃ policy : List ℝ → ℕ, Solves (query policy) m} 9 := by
  refine ⟨⟨fixed,fun X hx => ⟨480,upper hx⟩⟩,?_⟩
  rintro m ⟨p,hp⟩
  exact lower (regular p domain) open_domain inhabited (Subset.refl _) hp

end Parameters
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
