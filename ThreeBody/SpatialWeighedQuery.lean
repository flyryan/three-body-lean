module

public import ThreeBody.SpatialWeighedOrbits
public import ThreeBody.SpatialTimeMirrorCheck

/-! # Reading the known-mass schedules as adaptive queries -/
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

def ask (l : List ℕ) (past : List ℝ) := l[past.length]?.getD 0

lemma ordered (l : List ℕ) (J : Coeff) (past : List ℝ) (n : ℕ)
    (h : past.length+n=l.length) :
    answers (query (ask l)) J past n=((l.drop past.length).map J).reverse ++ past := by
  induction n generalizing past with
  | zero => simp [answers,show past.length=l.length by omega]
  | succ n ih =>
    have he : past.length<l.length := by omega
    rw [answers,ih _ (by simp; omega),List.drop_eq_getElem_cons he]
    simp only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,ask,query,List.getElem?_eq_getElem he,Option.getD_some]

theorem plan (r₀ : Prior) (J H : Coeff) :
    result (query (ask r₀.rows)) J r₀.rows.length=
      result (query (ask r₀.rows)) H r₀.rows.length ↔ r₀.reads J H := by
  unfold result
  rw [ordered _ _ _ _ (by simp),ordered _ H _ _ (by simp)]
  simp only [List.length_nil,List.drop_zero,List.append_nil,List.reverse_inj]
  exact List.map_eq_map_iff

/-- Matching answers to the same protocol among flights with a known
mass list and a collision at the given time. -/
def shares (X Y : Trial t) (r₀ : Prior) (F₀ : Sensor) (m : ℕ) :=
  Y.mass=X.mass ∧ r₀.compatible Y ∧
    result F₀ (Parameters.signal X) m=result F₀ (Parameters.signal Y) m

def FiniteAt (M : Masses) (r₀ : Prior) (t : ℝ) (F₀ : Sensor) (m : ℕ) :=
  ∀ X : Trial t, X.mass=M → r₀.compatible X →
    ∃ S : Finset (Trial t), (∀ Z∈S, Z.mass=M) ∧
      ∀ Y, shares X Y r₀ F₀ m → ∃ Z∈S, same M Z Y

theorem sufficient (M : Masses) (r₀ : Prior) (t : ℝ) :
    FiniteAt M r₀ t (query (ask r₀.rows)) r₀.rows.length := by
  intro X hm hx
  obtain ⟨S,_,hs,hh⟩ := enough hx
  subst M
  refine ⟨S,fun Z hz => (hs Z hz).1,fun Y hy => ?_⟩
  exact hh Y ⟨hy.1,hy.2.1,(plan _ _ _).mp hy.2.2⟩

end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
