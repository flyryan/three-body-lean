module

public import ThreeBody.SpatialSampleSign

/-! # Matching first collisions with discrepancies delayed to order thirteen or fifteen -/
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


namespace Sample
open Weighed Measurement
variable {X Y Z : Trial t} {r₀ : Prior} {m : ℕ}

open Many (empty Units)
variable {u₀ : Units M}

theorem make_conflict (hs : 0<s) (hz : z^2≤1/4) (hm : 10≤m) (hn : m≤19)
    (h : MirrorPair (exampleRow u₀ z 1) (exampleRow u₀ z (-1)) m) : Conflict M s m := by
  let i := exampleRow u₀ z 1
  let j := exampleRow u₀ z (-1)
  have ha : Possible i := u₀.physical (by linarith) (by norm_num) (by linarith) _
  have hb : Possible j := u₀.physical (by linarith) (by norm_num) (by linarith) _
  obtain ⟨t,⟨X,hx⟩,Y,hy⟩ := ((first u₀ hz (y₀:=1) (by norm_num)).and
    (first u₀ hz (y₀:=-1) (by norm_num))).exists
  have hj (n : ℕ) (he : n≤20) :
      Parameters.signal X n=Parameters.signal Y n ↔ i.coefficient n=j.coefficient n := by
    rw [hx.record,hy.record,ha.low he,hb.low he]
  apply Conflict.adjust (t:=t) _ hs
  refine ⟨X,Y,hx.system,hy.system,hx.first,hy.first,?_,?_,?_⟩
  · intro k hk
    apply (hj _ ((empty.higher hk).trans (by decide))).mpr
    by_cases he : k=16
    · subst k
      exact h.2.1
    apply h.1
    simp [empty,Prior.rows] at hk
    omega
  · exact (term_jet _ _ _ _ m).mpr fun n he => (hj n (by omega)).mpr (h.1 _ he)
  intro he
  exact h.2.2 ((hj (m+1) (by omega)).mp ((term_jet _ _ _ _ 20).mp he _ (by omega)))

theorem short (M : Masses) (ht : 0<t) : Conflict M t 12 := by
  obtain ⟨u₀⟩ := Many.units M
  exact make_conflict ht (by norm_num) (by decide) (by decide) (pairs_short u₀)

lemma long (hm : M.m₂≠M.m₃) (ht : 0<t) : Conflict M t 14 := by
  obtain ⟨u₀⟩ := Many.units M
  exact make_conflict ht (by norm_num) (by decide) (by decide) (pairs_long u₀ hm)

theorem unequal (hm : ¬Equal M) (ht : 0<t) : Conflict M t 14 := by
  by_cases h : M.m₁=M.m₂
  · exact long (by rw [←h]; exact fun h' => hm ⟨h,h'⟩) ht
  exact (long (M:=masses (masses M)) h ht).rotate

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
