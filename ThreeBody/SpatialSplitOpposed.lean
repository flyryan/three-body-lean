module

public import ThreeBody.SpatialSplitCross
public import ThreeBody.SpatialSplitSharp

/-! # Two equal records through fourteen for a prescribed unequal pair -/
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


namespace Crossing

def Active (x : Trial t) := x.hit ∧ 0<x.secondTest ∧ x.angularTest≠0

lemma active_plus (j : Launch (plus M ℓ r a) M 1 ℓ t P V D f) : Active j.trial := by
  refine ⟨j.hit,?_,?_⟩
  · rw [j.data.tests.1]
    change 0<second (M.G*M.m₁) cosine
    rw [second,sq]
    exact mul_pos (mul_pos M.grav M.h₁) (by norm_num)
  rw [j.data.tests.2]
  simp only [plus,side,atUnit,add_sub_cancel_left]
  exact (mul_pos (mul_pos (mul_pos M.grav M.h₁) positive) (by norm_num)).ne'

lemma active_minus (j : Launch (minus M ℓ r a) M 1 ℓ t P V D f) : Active j.trial := by
  refine ⟨j.hit,?_,?_⟩
  · rw [j.data.tests.1]
    change 0<second (M.G*M.m₁) (-cosine)
    rw [second,neg_sq,sq]
    exact mul_pos (mul_pos M.grav M.h₁) (by norm_num)
  rw [j.data.tests.2]
  simp only [minus,side,atUnit,add_sub_cancel_left]
  exact mul_ne_zero (mul_ne_zero (mul_pos M.grav M.h₁).ne' (neg_ne_zero.mpr positive.ne'))
      (by norm_num)

structure Opposed (x y : Trial t) (M : Masses) (r a : ℝ) : Prop where
  masses : x.mass=M ∧ y.mass=M
  global : x.life=univ ∧ y.life=univ
  time : 0<t
  early : ∀ s∈Ico 0 t, Sundman.ordinary (x.path s) ∧ Sundman.ordinary (y.path s)
  positive : total x.mass x.start x.speed≠0
  vector : total x.mass x.start x.speed=total y.mass y.start y.speed
  first : Active x
  next : Active y
  match14 : x.matched y 14
  separate : ¬x.agrees y 15
  slope : deriv x.size t=2*outerMass M*r
  signal : r≠0 → a=0 → x.SignalTest ∧ y.SignalTest

theorem compare (hd : M.m₂≠M.m₃)
    (j : Launch (plus M ℓ r a) M 1 ℓ t P V D f)
    (l : Launch (minus M ℓ r a) M 1 ℓ t Q W F g) : Opposed j.trial l.trial M r a := by
  have hv₁ : (plus M ℓ r a).p^2<(plus M ℓ r a).V := by
    simp only [plus,side,atUnit]
    linarith
  have hv₂ : (minus M ℓ r a).p^2<(minus M ℓ r a).V := hv₁
  refine ⟨⟨rfl,rfl⟩,⟨j.global hv₁,l.global hv₂⟩,j.run.positive,
    fun s hs => ⟨(j.run.before s hs).2,(l.run.before s hs).2⟩,
    ?_,?_,active_plus j,active_minus l,
    ⟨?_,l.data.signed.symm.trans j.data.signed,l.data.square.symm.trans j.data.square⟩,?_,
    TurningRay.slope j,fun hr ha => ⟨TurningRay.decisive j hr ha,TurningRay.decisive l hr ha⟩⟩
  · change total M P V≠0
    rw [j.vector]
    exact j.allowed.angular_ne hv₁
  · change total M P V=total M Q W
    rw [j.vector,l.vector]
    rfl
  · apply (term_jet _ _ _ _ _).mpr
    intro n hn
    exact (j.coefficient (by omega : n≤20)).trans ((agree _ _ _ _ hn).trans
      (l.coefficient (by omega : n≤20)).symm)
  intro h
  have he := (term_jet _ _ _ _ _).mp h 15 (by decide)
  exact change hd j.units.close r a ((j.coefficient (by decide : 15≤20)).symm.trans
    (he.trans (l.coefficient (by decide : 15≤20))))

end Crossing
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
