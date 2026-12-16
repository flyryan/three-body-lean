module

public import ThreeBody.SpatialLiftGeometry

/-! # Realizing each physical coefficient through order 20 at a first collision -/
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
variable {x y d A B w : E} {e ι : ℝ}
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

/-- An ordinary start leading to the prescribed first collision. -/
structure Launch (i : Data) (M : Masses) (R ℓ t : ℝ) (Q V : Triple3)
    (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  allowed : Possible i
  units : ScaleFor i M R ℓ
  run : Fork.Actual M (energy i) t (point R) (velocity i R) (ray i) Q V D f

theorem Possible.provide (hi : Possible i) (hG : 0<G) :
    ∃ (M : Masses) (R ℓ : ℝ), M.G=G ∧ ScaleFor i M R ℓ ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V D f, Launch i M R ℓ t Q V D f := by
  obtain ⟨M,R,ℓ,hg,h⟩ := hi.masses hG
  refine ⟨M,R,ℓ,hg,h,?_⟩
  have hx : 0 < ‖point R‖ := by rw [length h.far]; exact h.far
  filter_upwards [Fork.actual M (energy i) hx (velocity i R) hi.unit] with t ht
  obtain ⟨Q,V,D,f,k⟩ := ht
  exact ⟨Q,V,D,f,hi,h,k⟩

namespace Launch
variable (j : Launch i M R ℓ t Q V D f)
include j

lemma vector : total M Q V=angular i := by
  have h := j.run.sight.spin j.run.maximal.flight.origin
    (show Sundman.ordinary (f 0) by rw [j.run.maximal.position]; exact j.run.ordinary)
  rwa [j.run.maximal.position,j.run.maximal.velocity.deriv,Drifting.outerSpin,
    j.run.place,j.run.rate,momentum j.units] at h

lemma global (hv : i.p^2 < i.V) : D=univ := by
  by_contra h
  apply j.allowed.angular_ne hv
  rw [←j.vector]
  apply vector_eq
  intro x y
  rw [←angular_vector,inner_zero_left]
  by_contra h'
  exact h (j.run.maximal.all x y h')

lemma inside : innerMass M*instant M (energy i) f t=5*i.Λ*i.a/9 := by
  have h := j.units
  have hr := h.far
  rw [Site.inner_energy,j.run.sight.exterior_at,j.run.place,j.run.rate,length hr,
    j.allowed.magnitude]
  have hg : outerMass M*Detection.gravity M/R=i.I*i.g := by
    rw [←h.weight,←h.full,Detection.gravity]
    field_simp
  rw [hg,←mul_assoc,h.weight,energy]
  ring

lemma scale : 9*instant M (energy i) f t/(5*ℓ^2)=i.a := by
  have hl := j.units.close
  rw [div_eq_iff (by positivity : 5*ℓ^2≠0)]
  apply mul_left_cancel₀ (inner_pos M).ne'
  have hh := j.inside
  rw [←j.units.cusp] at hh
  linarith only [hh]

lemma state :
    snapshot M ℓ (instant M (energy i) f t) (jacobi M f t) (deriv (jacobi M f) t) (ray i)=i := by
  have h := j.units
  have hr := h.far
  rw [j.run.place,j.run.rate,snapshot,length hr,j.allowed.magnitude,angle,projected j.allowed,radial,
    h.weight,h.cusp,h.full,h.single,h.shift,h.mix,j.scale,
    mul_div_cancel_left₀ _ hr.ne',mul_div_cancel_left₀ _ (pow_pos hr 2).ne',
    mul_div_cancel_left₀ _ hr.ne',mul_div_cancel_left₀ _ (pow_pos hr 2).ne']

lemma coefficient (hn : n≤20) :
    term (chart (inertiaAt M f) t) n=i.coefficient n := by
  rw [observed j.run.sight j.units.cube j.run.maximal j.run.ordinary hn,j.state]

end Launch

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
