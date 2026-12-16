module

public import ThreeBody.SpatialOddTestMinimum

/-! # Changing the overall size of a contact record at fixed gravity -/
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


namespace SymmetryQueries
open OddTest
variable {j : Data} {X : Trial t} {m : ℕ} {l : ℝ}

def amplify (b : ℝ) (i : Data) : Data := {i with I := b*i.I, Λ := b*i.Λ}

lemma allowed (hi : Possible i) (hb : 0<b) : Possible (amplify b i) :=
  ⟨mul_pos hb hi.size,mul_pos hb hi.cusp,hi.single,hi.apart,by
    change b*i.I*i.g*i.r=b*i.Λ*i.h
    linear_combination b*hi.balance,
    hi.gravity,hi.cosine,hi.speed,hi.gram⟩

lemma unchanged (b : ℝ) (i : Data) (n : ℕ) :
    Program.fill (Program.input (amplify b i)) n=Program.fill (Program.input i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Program.fill,Program.fill,ih]
    rfl

theorem readings (b : ℝ) (i : Data) (n : ℕ) :
    record (amplify b i) n=b*record i n := by
  unfold record Program.coefficient Program.batch Program.book
  rw [unchanged]
  change b*i.I*_+b*i.Λ*_=b*(i.I*_+i.Λ*_)
  rw [mul_add b,←mul_assoc,←mul_assoc b]
  rfl

lemma possible (hi : Possible i) (hv : i.p^2 < i.V) (hG : 0<G) :
    ∃ t : ℝ, ∃ X : Trial t, At G X ∧ Parameters.signal X=record i := by
  obtain ⟨M,R,y₀,hg,_,h⟩ := hi.provide hG
  obtain ⟨t,P,V,D,f,j⟩ := h.exists
  obtain ⟨X,_,h₁,_,_,hp⟩ := move j hv (by norm_num : (0:ℝ)<1) j.run.positive (by simp)
  rw [hg] at h₁
  exact ⟨_,X,h₁,by rw [hp];funext n;simp [Similarity.change,Similarity.weight]⟩

end SymmetryQueries
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
