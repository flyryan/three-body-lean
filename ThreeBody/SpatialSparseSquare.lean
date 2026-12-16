module

public import ThreeBody.SpatialPrefixDichotomy

/-! # Eight coefficients and one last quadratic measurement -/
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


namespace Sparse

open Counts Turning
variable {J : Coeff} {j : Data} {X Y Z : Trial t}

open Lift.Prefix Continuum

/-- Nine coefficients, independent of the orbit, masses, angle and date. -/
def nine : Finset ℕ := insert 16 Resolve.eight

theorem count : nine.card=9 := by decide +kernel

structure Input (J : Coeff) (i : Data) : Prop where
  eight : Reads J i
  last : J 16=i.c16

lemma input_iff (h : Possible i) : Input J i ↔ ∀ k∈nine, i.coefficient k=J k := by
  constructor
  · rintro ⟨u,v⟩ k hk
    simp only [nine,Resolve.eight,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact v.symm
    · exact u.size.symm
    · exact u.slope.symm
    · exact u.cusp.symm
    · exact u.speed.symm
    · exact u.square.symm
    · exact u.quadratic.symm
    · exact u.cubic.symm
    exact u.quartic.symm
  intro u
  exact ⟨⟨h,(u 0 (by decide +kernel)).symm,(u 3 (by decide +kernel)).symm,
    (u 4 (by decide +kernel)).symm,(u 6 (by decide +kernel)).symm,
    (u 8 (by decide +kernel)).symm,(u 10 (by decide +kernel)).symm,
    (u 12 (by decide +kernel)).symm,(u 14 (by decide +kernel)).symm⟩,
    (u 16 (by decide +kernel)).symm⟩

/-- Subtract a known multiple of the radial velocity component.
The only dependence of the last measurement on the remaining variable
is now its square. -/
def centered (i : Data) := i.y-5*i.p*i.z

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
lemma complete_square (i : Data) :
    i.c16=(setY i (5*i.p*i.z)).c16+rate i*(centered i)^2 := by
  simp only [Data.c16,setY,centered,Prefix.rate]
  ring

lemma anchored (hr : Facts i j) (hs : side i=side j) :
    (setY i (5*i.p*i.z)).c16=(setY j (5*j.p*j.z)).c16 := by
  let a := setY i (5*i.p*i.z)
  let b := setY j (5*j.p*j.z)
  have hr' : Rel a b := by
    refine ⟨⟨hr.size,hr.cusp,hr.radial,hr.speed,hr.signed,hr.total,
      hr.single,hr.mix,hr.cosine,hr.split⟩,?_⟩
    change i.z*(5*i.p*i.z)=j.z*(5*j.p*j.z)
    rw [hr.radial]
    linear_combination 5*j.p*hr.cosine
  apply Aligned.sixteen _ hr'
  by_cases hz : i.z=0
  · have hz' : j.z=0 := sq_eq_zero_iff.mp (by rw [←hr.cosine,hz];norm_num)
    simpa only [Prefix.Aligned,a,b,setY,hz,hz',mul_zero,neg_zero,true_and,and_true] using
      sq_eq_sq_iff_eq_or_eq_neg.mp hr.split
  exact Prefix.along hr' hz hs

lemma squared (hi : Input J i) (hj : Input J j) (hs : key i=key j) :
    (centered i)^2=(centered j)^2 := by
  have hr := facts hi.eight hj.eight (congrArg Prod.fst hs)
  have he := hi.last.symm.trans hj.last
  have he' : rate i=rate j := by rw [Prefix.rate,Prefix.rate,hr.cusp,hr.single]
  rw [complete_square i,complete_square j,anchored hr (congrArg Prod.snd hs),he'] at he
  exact mul_left_cancel₀ (rate_pos hj.eight.possible).ne' (add_left_cancel he)

end Sparse
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
