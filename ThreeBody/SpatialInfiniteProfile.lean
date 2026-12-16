module

public import ThreeBody.SpatialInfiniteTune

/-! # Actual launches with the same masses, velocity slope, energy and angular vector -/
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

namespace Continuum

variable {X Y : Trial t} {b c : ℝ}

/-- All states start at regular positions, first meet at the assigned
date and have a complete history under binary continuation. -/
structure Profile (M : Masses) (I₀ d₀ H₀ : ℝ) (L : E) (X : Trial t) : Prop where
  mass : X.mass=M
  whole : X.life=univ
  positive : 0<t
  start : Sundman.ordinary X.start
  first : ∀ s∈Ico 0 t, Sundman.ordinary (X.path s)
  pair : lengthAt X.path t=0
  value : X.size t=I₀
  ordinary : deriv X.size t=d₀
  energy : X.energy=H₀
  angular : total M X.start X.speed=L

def Fits (i : Data) (M : Masses) (b : ℝ) (X : Trial t) : Prop :=
  Profile M i.I (2*i.I*i.p) (energy i) (angular i) X ∧
  ∀ n≤16, Sweep.readings X.size t n=(setY i b).coefficient n

namespace Family
variable (h : Family i M R ℓ)
include h

theorem shoot (hb : b∈Ioo 0 (lateral i)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ X : Trial t, Fits i M b X := by
  filter_upwards [(h.fixed b).launch (h.adjusted hb)] with t ht
  obtain ⟨Q,V,D,f,j⟩ := ht
  refine ⟨j.trial,⟨rfl,j.global h.active,j.run.positive,j.run.ordinary,
    fun _ hs => (j.run.before _ hs).2,j.run.sight.zero,?_,?_,j.data.signed.symm,j.vector⟩,
    fun n hn => j.data.reads _ (by omega)⟩
  · change inertiaAt M f t=i.I
    rw [j.run.sight.inertia,j.run.place,Lift.length h.scale.far,h.scale.weight]
  change deriv (inertiaAt M f) t=2*i.I*i.p
  have h₁ := j.run.sight.expansion
  rw [j.run.place,j.run.rate,Lift.radial,dilationAt] at h₁
  change deriv (inertiaAt M f) t/2=outerMass M*(R^2*i.p) at h₁
  rw [←mul_assoc,h.scale.weight] at h₁
  linarith only [h₁]

lemma same15 (hx : Fits i M b X) (hy : Fits i M c Y) : X.agrees Y 15 := by
  rw [Double.Trial.agrees,term_jet]
  intro n hn
  have hx' := (hx.2 n (by omega)).trans (h.low b hn)
  exact hx'.trans ((hy.2 n (by omega)).trans (h.low c hn)).symm

lemma distinct (hb : b∈Ioo 0 (lateral i)) (hc : c∈Ioo 0 (lateral i))
    (hx : Fits i M b X) (hy : Fits i M c Y) (ha : X.agrees Y 16) : b=c := by
  have he := (term_jet _ _ _ _ _).mp ha 16 le_rfl
  exact h.separated hb hc ((hx.2 _ le_rfl).symm.trans (he.trans (hy.2 _ le_rfl)))

end Family

end Continuum
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
