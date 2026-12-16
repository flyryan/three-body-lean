module

public import ThreeBody.SpatialSplitFlight

/-! # The first difference for actual global motions -/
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

namespace TurningRay
variable {r₀ : ℝ}

theorem together (j : Launch (first r u a) M R ℓ t P V D f)
    (l : Launch (next r u a) N S k t Q W F g)
    (hu : u^2≤1/100) (hn : u≠0) :
    Witness j.trial l.trial r u a := by
  have hv := band hu
  have hv₁ : (first r u a).p^2<(first r u a).V := by
    simp only [first]
    linarith only [hv]
  have hv₂ : (next r u a).p^2<(next r u a).V := hv₁
  have hc (n : ℕ) (hle : n≤20) :
      Sweep.readings j.trial.size t n-Sweep.readings l.trial.size t n=
        (first r u a).coefficient n-(next r u a).coefficient n := by
    rw [j.data.reads n hle,l.data.reads n hle]
  refine ⟨⟨j.global hv₁,l.global hv₂⟩,j.run.positive,
    fun s hs => ⟨(j.run.before s hs).2,(l.run.before s hs).2⟩,
    compare_ratios j.units l.units,?_,?_,?_,?_,?_,?_,?_,
    fun hr ha => ⟨decisive j hr ha,decisive l hr ha⟩⟩
  · change inertiaAt M f t=1
    rw [j.run.sight.inertia,j.run.place,length j.units.far,j.units.weight]
    rfl
  · rw [slope j]
    simp [first]
  · change total M P V≠0
    rw [j.vector]
    exact j.allowed.angular_ne hv₁
  · change total M P V=total N Q W
    rw [j.vector,l.vector]
    rfl
  · rw [←j.data.signed]
    simp [energy,first]
  · rw [hc 17 (by decide),Data.coefficient,Data.coefficient,delta]
  apply at_first_difference (by decide) j.hit
  · refine ⟨?_,l.data.signed.symm.trans j.data.signed,l.data.square.symm.trans j.data.square⟩
    apply (term_jet _ _ _ _ _).mpr
    intro n hle
    exact sub_eq_zero.mp ((hc n (by omega)).trans (sub_eq_zero.mpr (agree r u a hle)))
  intro h
  have hs := (term_jet _ _ _ _ _).mp h 17 (by decide)
  exact split r a hn (sub_eq_zero.mp ((hc 17 (by decide)).symm.trans (sub_eq_zero.mpr hs)))

theorem realize (G r a : ℝ) (hG : 0<G) (hu : u^2≤1/100) (hn : u≠0) :
    ∃ M N : Masses, M.G=G ∧ N.G=G ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ x y : Trial t,
        x.mass=M ∧ y.mass=N ∧ Witness x y r u a := by
  obtain ⟨M,R,ℓ,hg,_,h⟩ := (first_possible r a hu).provide hG
  obtain ⟨N,S,k,hg',_,l⟩ := (next_possible r a hu).provide hG
  refine ⟨M,N,hg,hg',?_⟩
  filter_upwards [h,l] with t ht kt
  obtain ⟨P,V,D,f,j⟩ := ht
  obtain ⟨Q,W,F,g,l⟩ := kt
  exact ⟨j.trial,l.trial,rfl,rfl,together j l hu hn⟩

end TurningRay
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
