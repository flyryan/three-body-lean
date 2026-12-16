module

public import ThreeBody.SpatialWeighedRecovery

/-! # Supplying the mass labels without identifying the colliding pair -/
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

variable {r₀ : Prior}

abbrev Label := Fin 3 × Bool × Bool × Bool

def system (M : Masses) : Fin 3 → Masses := ![M,masses M,masses (masses M)]

def label (M : Masses) (r₀ : Prior) (X : Trial t) (k : Label) : Prop :=
  ∃ (v : X.View) (i : Data), Describes v i ∧ v.mass=system M k.1 ∧ signs r₀ i=k.2

lemma number (hx : X.mass=M) (v : X.View) : ∃ k, v.mass=system M k := by
  subst M
  rcases v.cycle with h|h|h
  · exact ⟨0,h.1⟩
  · exact ⟨1,h.1⟩
  exact ⟨2,h.1⟩

def same (M : Masses) (X Y : Trial t) :=
  FixedOrbit M X.start X.speed Y.start Y.speed X.life Y.life X.path Y.path

lemma determined (hx : X.mass=M) (hy : Y.mass=M) (h : X.hit)
    (he : X.energy=Y.energy) (hr : X.agrees Y 16) : same M X Y := by
  subst M
  have h₂ := Y.valid
  rw [hy] at h₂
  unfold Double.Trial.energy at he
  rw [hy] at he
  apply (sixteen_orbit X.valid h₂ he.symm X.inside h).mp
  unfold Double.Trial.agrees Double.Trial.size at hr
  rw [hy] at hr
  exact ⟨Y.inside,hr⟩

lemma recorded {v : X.View} (hx : r₀.compatible X) (hv : Describes v i) :
    r₀.holds (energy i) (spin i) := by rw [hv.signed,hv.square]; exact hx.2

theorem one {k : Label} (hx : X.mass=M) (hy : Y.mass=M) (h : r₀.compatible X)
    (h' : r₀.compatible Y) (hl : label M r₀ X k) (hr : label M r₀ Y k)
    (he : r₀.reads (Parameters.signal X) (Parameters.signal Y)) : same M X Y := by
  obtain ⟨v,i,hi,hu,hb⟩ := hl
  obtain ⟨w,j,hj,hu',hb'⟩ := hr
  have hp : Pair r₀ i j := by
    refine ⟨hi.possible,hj.possible,recorded h hi,recorded h' hj,?_,?_⟩
    · obtain ⟨R,l,hv⟩ := hi.units
      obtain ⟨S,m,hw⟩ := hj.units
      rw [hu] at hv
      rw [hu'] at hw
      exact ⟨_,R,l,S,m,hv,hw⟩
    intro n hn
    have h₂ : n≤20 := (r₀.higher hn).trans (by decide)
    exact (hi.reads _ h₂).symm.trans ((he _ hn).trans (hj.reads _ h₂))
  obtain rfl := hp.recover (hb.trans hb'.symm)
  apply determined hx hy h.1 (hi.signed.symm.trans hj.signed)
  apply (term_jet _ _ _ _ _).mpr
  exact fun n hn => (hi.reads _ (by omega)).trans (hj.reads n (by omega)).symm

end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
