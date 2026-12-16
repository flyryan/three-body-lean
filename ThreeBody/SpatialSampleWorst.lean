module

public import ThreeBody.SpatialSampleReliable
public import ThreeBody.SpatialFixedDateAdmits

/-! # Worst-case precision for a given mass list and collision date -/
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

open Many (empty)
open Resolution (Suffices)

def Enough (M : Masses) (t α : ℝ) : Prop :=
  ∀ X : Trial t, X.mass=M → X.hit → Reliable X empty α

def Works (M : Masses) (t : ℝ) (m : ℕ) : Prop :=
  ∀ (X Y : Trial t), X.mass=M → X.hit → fits empty X Y → X.agrees Y m → same M X Y

/-- The rivals hit for the first time on the specified date. -/
def Conflict (M : Masses) (t : ℝ) (m : ℕ) : Prop :=
  ∃ X Y : Trial t, X.mass=M ∧ Y.mass=M ∧ Dates.First X ∧ Dates.First Y ∧
    empty.reads (Parameters.signal X) (Parameters.signal Y) ∧
    X.agrees Y m ∧ ¬X.agrees Y 20

lemma possible (h : X.hit) : empty.compatible X := ⟨h,by simp [empty,Prior.holds]⟩

lemma upper (h : Works M t m) (ha : (m:ℝ)/3≤α) : Enough M t α := by
  intro X hx hh
  have hd : Decides X empty m := by
    intro Y Z hy hz hj
    rw [hx]
    exact h _ _ (hy.1.trans hx) hy.2.1.1
      ⟨hz.1.trans hy.1.symm,hz.2.1,fun k hk => (hy.2.2 k hk).symm.trans (hz.2.2 k hk)⟩ hj
  obtain ⟨_,hc,h⟩ := suffice (possible hh) hd
  exact sufficient h hc ha

lemma lower (h : Conflict M t m) (he : Enough M t α) : ((m+1:ℕ):ℝ)/3≤α := by
  obtain ⟨X,Y,hx,hy,ha,hb,hr,hj,hn⟩ := h
  by_contra! ha'
  have hw := needs (he X hx ha.2.1) ha' X Y ⟨rfl,possible ha.2.1,fun _ _ => rfl⟩
    ⟨hy.trans hx.symm,possible hb.2.1,hr⟩ hj
  exact hn ((weaker rfl (hy.trans hx.symm) hw).all_orders _)

lemma works_of_order (h : Suffices M m) (t : ℝ) : Works M t m := by
  intro X Y hx hh hf hj
  subst M
  exact from_order h _ _ ⟨rfl,possible hh,fun _ _ => rfl⟩ hf hj

lemma conflict (hs : 0<t) (h : ¬Suffices M m) (hm : 16≤m) : Conflict M t m := by
  obtain ⟨X,Y,hx,hy,ha,hb,hj,hn⟩ := not_not.mp (mt (Dates.first_iff M m hs).mpr h)
  refine ⟨X,Y,hx,hy,ha,hb,?_,hj,hn⟩
  exact fun k hk => (term_jet _ _ _ _ m).mp hj k ((empty.higher hk).trans hm)

theorem above (hs : 0<t) (hm : 16≤m) (hl : ¬Suffices M m) (hu : Suffices M (m+1)) :
    Enough M t α ↔ ((m+1:ℕ):ℝ)/3≤α :=
  ⟨lower (conflict hs hl hm),upper (works_of_order hu t)⟩

lemma already (h : Suffices M 16) (t : ℝ) : Works M t 15 := by
  intro X Y hx hh hf hj
  refine works_of_order h t X Y hx hh hf ((term_jet _ _ _ _ 16).mpr ?_)
  intro k hk
  by_cases h₀ : k≤15
  · exact (term_jet _ _ _ _ 15).mp hj _ h₀
  have : k=16 := by omega
  subst k
  exact hf.2.2 16 (by simp [empty,Prior.rows])

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
