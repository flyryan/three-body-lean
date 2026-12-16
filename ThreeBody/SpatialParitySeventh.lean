module

public import ThreeBody.SpatialParityDate

/-! # An ordinary observation can separate motions that no seventh order distinguishes -/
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


namespace Parity
open Weighed
open Many (Units Realizes empty)
variable {X Y : Trial t} {j : Data} {m : ℕ} {K T₀ ε ρ z' y₀ : ℝ} {u₀ : Units M}

variable {Z W : Trial t}

lemma Case.fits_of (hx : Case M X) (hy : Case M Y)
    (hr : empty.reads (Parameters.signal X) (Parameters.signal Y)) : fits empty X Y :=
  ⟨hy.mass.trans hx.mass.symm,Sample.possible hy.eligible.2.2.2.1,hr⟩

lemma distinct_by_row (hx : Case M X) (hy : Case M Y)
    (h : Parameters.signal X n≠Parameters.signal Y n) : ¬same M X Y :=
  fun he => h ((term_jet _ _ _ _ _).mp ((Sample.weaker hx.mass hy.mass he).all_orders n)
    _ le_rfl)

def Rivals (M : Masses) (X Y Z : Trial t) : Prop :=
  Case M Y ∧ Case M Z ∧ fits empty X Y ∧ fits empty X Z ∧ ¬same M Y Z

theorem Quartet.rivals (h : Quartet M X Y Z W) : Rivals M X X Y ∧ Rivals M X Z W :=
  ⟨⟨h.a,h.b,h.a.fits_of h.a (fun _ _ => rfl),h.a.fits_of h.b h.test.pair,
      distinct_by_row h.a h.b h.test.angle⟩,
    ⟨h.c,h.d,h.a.fits_of h.c h.test.cross,h.a.fits_of h.d h.test.other,
      distinct_by_row h.c h.d h.test.twist⟩⟩

/-- A single set of answers defeats every possible choice of a seventh
coefficient. The same two pairs witness failure even if all coefficients
of one parity are provided at once. -/
theorem each_parity (hm : ¬Sample.Equal M) (ht : 0<t) :
    ∃ X Y Z W : Trial t, Rivals M X X Y ∧ Rivals M X Z W ∧
      (∀ n, Odd n → Parameters.signal X n=Parameters.signal Y n) ∧
      (∀ n, Even n → Parameters.signal Z n=Parameters.signal W n) := by
  obtain ⟨X,Y,Z,W,h⟩ := four hm ht
  refine ⟨X,Y,Z,W,h.rivals.1,h.rivals.2,?_,?_⟩
  · intro n hn
    have hh := h.test.flat n (Nat.odd_iff.mp hn)
    exact hh.1.trans hh.2.symm
  intro n hn
  rw [h.test.reverse,hn.neg_one_pow,one_mul]

/-- The seventh order may depend on the six answers, the masses,
gravity, and the time to first collision. The last measurement in the
positive result is instead one value of the size at an ordinary date. -/
theorem seventh (hm : ¬Sample.Equal M) (ht : 0<t) :
    ∃ X : Trial t, Case M X ∧ Sample.Reliable X empty (20/3) ∧
      ∀ n : ℕ, ∃ Y Z : Trial t, Rivals M X Y Z ∧
        Parameters.signal Y n=Parameters.signal Z n := by
  obtain ⟨X,Y,Z,W,h⟩ := four hm ht
  refine ⟨X,h.a,Sample.one_more (Sample.possible h.a.eligible.2.2.2.1),?_⟩
  intro n
  rcases h.test.at_order n with he|he
  · exact ⟨X,Y,h.rivals.1,he⟩
  exact ⟨Z,W,h.rivals.2,he⟩

end Parity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
